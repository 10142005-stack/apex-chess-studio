import React, { useCallback, useEffect, useMemo, useRef, useState } from "react";

const ENGINE = String.raw`
const W=1,B=-1, P=1,N=2,BI=3,R=4,Q=5,K=6;
const VALUE=[0,100,320,335,500,950,20000], MATE=30000, INF=32000;
const START="rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1";
const KN=[-33,-31,-18,-14,14,18,31,33], DI=[-17,-15,15,17], OR=[-16,-1,1,16];
const PROMOS=[Q,R,BI,N], CASTLE={K:1,Q:2,k:4,q:8};
let seed=0x9e3779b9;
function rnd(){seed=(seed+0x6d2b79f5)|0;let t=seed;t=Math.imul(t^(t>>>15),t|1);t^=t+Math.imul(t^(t>>>7),t|61);return (t^(t>>>14))>>>0}
const ZP=Array.from({length:13},()=>new Uint32Array(128));
for(let p=0;p<13;p++)for(let s=0;s<128;s++)ZP[p][s]=rnd();
const ZC=Uint32Array.from({length:16},rnd), ZE=Uint32Array.from({length:8},rnd), ZS=rnd();
function ix(p){return p+6}
function squareName(s){return String.fromCharCode(97+(s&7))+String(1+(s>>4))}
function parseSquare(t){return (t.charCodeAt(1)-49)*16+t.charCodeAt(0)-97}
function fresh(){return {b:new Int8Array(128),side:W,castle:15,ep:-1,half:0,full:1,hash:0,history:[]}}
function hashBoard(g){let h=0;for(let s=0;s<128;s++){if(s&0x88){s+=7;continue}let p=g.b[s];if(p)h^=ZP[ix(p)][s]}h^=ZC[g.castle];if(g.ep>=0)h^=ZE[g.ep&7];if(g.side===B)h^=ZS;return h>>>0}
function loadFen(fen){let g=fresh(),a=fen.split(/\s+/),r=a[0].split("/");for(let y=0;y<8;y++){let x=0;for(const c of r[7-y]){if(c>="1"&&c<="8")x+=+c;else{let t="pnbrqk".indexOf(c.toLowerCase())+1;g.b[y*16+x++]=c===c.toUpperCase()?t:-t}}}g.side=a[1]==="w"?W:B;g.castle=0;for(const c of a[2])g.castle|=CASTLE[c]||0;g.ep=a[3]==="-"?-1:parseSquare(a[3]);g.half=+(a[4]||0);g.full=+(a[5]||1);g.hash=hashBoard(g);g.history=[g.hash];return g}
function fen(g){let out=[];for(let y=7;y>=0;y--){let row="",n=0;for(let x=0;x<8;x++){let p=g.b[y*16+x];if(!p)n++;else{if(n)row+=n,n=0;row+=" pnbrqk"[Math.abs(p)][p>0?"toUpperCase":"toLowerCase"]()}}if(n)row+=n;out.push(row)}return out.join("/")+" "+(g.side===W?"w":"b")+" "+([1,2,4,8].filter(x=>g.castle&x).map(x=>({1:"K",2:"Q",4:"k",8:"q"}[x])).join("")||"-")+" "+(g.ep<0?"-":squareName(g.ep))+" "+g.half+" "+g.full}
function king(g,c){for(let s=0;s<128;s++){if(s&0x88){s+=7;continue}if(g.b[s]===c*K)return s}return -1}
function attacked(g,s,by){for(const d of [-17,-15]){let q=s+by*d;if(!(q&0x88)&&g.b[q]===by*P)return true}for(const d of KN){let q=s+d;if(!(q&0x88)&&g.b[q]===by*N)return true}for(const d of DI){for(let q=s+d;!(q&0x88);q+=d){let p=g.b[q];if(p){if(p===by*BI||p===by*Q)return true;break}}}for(const d of OR){for(let q=s+d;!(q&0x88);q+=d){let p=g.b[q];if(p){if(p===by*R||p===by*Q)return true;break}}}for(let d=-17;d<=17;d++){if(d===0||Math.abs(d)===1||Math.abs(d)===16||Math.abs(d)===15||Math.abs(d)===17){let q=s+d;if(!(q&0x88)&&g.b[q]===by*K)return true}}return false}
function add(m,a,b,p=0,f=0){m.push({from:a,to:b,promo:p,flags:f})}
function pseudo(g){let m=[],c=g.side,opp=-c;for(let s=0;s<128;s++){if(s&0x88){s+=7;continue}let pc=g.b[s];if(!pc||Math.sign(pc)!==c)continue;let t=Math.abs(pc);
 if(t===P){let d=c*16,n=s+d,rank=s>>4,pr=c===W?7:0;if(!(n&0x88)&&!g.b[n]){if((n>>4)===pr)for(const p of PROMOS)add(m,s,n,p,8);else{add(m,s,n);let nn=n+d;if((rank===1&&c===W||rank===6&&c===B)&&!g.b[nn])add(m,s,nn,0,0)}}for(const dx of [-1,1]){let q=n+dx;if(q&0x88)continue;if(g.b[q]&&Math.sign(g.b[q])===opp||q===g.ep){let f=(q===g.ep?3:1);if((q>>4)===pr)for(const p of PROMOS)add(m,s,q,p,f|8);else add(m,s,q,0,f)}}}
 else if(t===N){for(const d of KN){let q=s+d;if(!(q&0x88)&&Math.sign(g.b[q])!==c)add(m,s,q,0,g.b[q]?1:0)}}
 else{let dirs=t===BI?DI:t===R?OR:t===Q?DI.concat(OR):DI.concat(OR);for(const d of dirs){for(let q=s+d;!(q&0x88);q+=d){if(Math.sign(g.b[q])===c)break;add(m,s,q,0,g.b[q]?1:0);if(g.b[q]||t===K)break}}}
 if(t===K){let y=c===W?0:7,home=y*16+4;if(s===home&&!attacked(g,s,opp)){let k=c===W?1:4,q=c===W?2:8;if(g.castle&k&&!g.b[home+1]&&!g.b[home+2]&&g.b[home+3]===c*R&&!attacked(g,home+1,opp)&&!attacked(g,home+2,opp))add(m,s,home+2,0,4);if(g.castle&q&&!g.b[home-1]&&!g.b[home-2]&&!g.b[home-3]&&g.b[home-4]===c*R&&!attacked(g,home-1,opp)&&!attacked(g,home-2,opp))add(m,s,home-2,0,4)}}
 }return m}
function make(g,m){let {from:a,to:b,promo,flags}=m,p=g.b[a],c=g.side,captured=(flags&2)?g.b[b-c*16]:g.b[b],capSq=(flags&2)?b-c*16:b;
 const u={a,b,p,captured,capSq,castle:g.castle,ep:g.ep,half:g.half,full:g.full,hash:g.hash};
 let h=g.hash^ZC[g.castle];if(g.ep>=0)h^=ZE[g.ep&7];h^=ZP[ix(p)][a];g.b[a]=0;
 if(captured){h^=ZP[ix(captured)][capSq];g.b[capSq]=0}
 if(flags&4){let rs=b>a?b+1:b-2,rd=b>a?b-1:b+1,rp=g.b[rs];h^=ZP[ix(rp)][rs]^ZP[ix(rp)][rd];g.b[rd]=rp;g.b[rs]=0;u.rs=rs;u.rd=rd;u.rp=rp}
 let np=promo?c*promo:p;g.b[b]=np;h^=ZP[ix(np)][b];g.castle&=a===4?~3:a===116?~12:a===0?~2:a===7?~1:a===112?~8:a===119?~4:15;g.castle&=b===0?~2:b===7?~1:b===112?~8:b===119?~4:15;
 g.ep=Math.abs(b-a)===32?a+c*16:-1;g.half=(Math.abs(p)===P||captured)?0:g.half+1;if(c===B)g.full++;g.side=-c;h^=ZC[g.castle];if(g.ep>=0)h^=ZE[g.ep&7];h^=ZS;g.hash=h>>>0;g.history.push(g.hash);return u}
function unmake(g,u){g.history.pop();g.b[u.a]=u.p;g.b[u.b]=0;if(u.captured)g.b[u.capSq]=u.captured;if(u.rs!==undefined){g.b[u.rs]=u.rp;g.b[u.rd]=0}g.side=-g.side;g.castle=u.castle;g.ep=u.ep;g.half=u.half;g.full=u.full;g.hash=u.hash}
function legal(g){let c=g.side,ms=pseudo(g),out=[];for(const m of ms){let u=make(g,m);if(!attacked(g,king(g,c),-c))out.push(m);unmake(g,u)}return out}
function rep(g){let n=0;for(let i=g.history.length-1;i>=Math.max(0,g.history.length-1-g.half);i--)if(g.history[i]===g.hash&&++n>=3)return true;return false}
function insufficient(g){let pieces=[],bishops=[];for(let s=0;s<128;s++){if(s&0x88){s+=7;continue}let p=g.b[s];if(p&&Math.abs(p)!==K){pieces.push(Math.abs(p));if(Math.abs(p)===BI)bishops.push(((s>>4)+(s&7))&1)}}if(!pieces.length||pieces.length===1&&pieces[0]===N)return true;return pieces.every(x=>x===BI)&&bishops.every(x=>x===bishops[0])}
const MG=[0,82,337,365,477,1025,0],EG=[0,94,281,297,512,936,0],PH=[0,0,1,1,2,4,0];
function pst(t,s,eg){let x=s&7,y=s>>4;if(t===P)return (eg?y*9:y*5)+Math.round((3.5-Math.abs(3.5-x))*(eg?2:3));if(t===N)return Math.round((7-Math.abs(3.5-x)-Math.abs(3.5-y))*(eg?11:13));if(t===BI)return Math.round((7-Math.abs(3.5-x)-Math.abs(3.5-y))*(eg?6:7));if(t===R)return y*(eg?2:1);if(t===Q)return Math.round((7-Math.abs(3.5-x)-Math.abs(3.5-y))*(eg?2:1));return eg?Math.round((7-Math.abs(3.5-x)-Math.abs(3.5-y))*12):-Math.round((7-Math.abs(3.5-x)-Math.abs(3.5-y))*8)}
function evaluate(g){let mg=0,eg=0,phase=0;for(let s=0;s<128;s++){if(s&0x88){s+=7;continue}let p=g.b[s];if(!p)continue;let t=Math.abs(p),side=Math.sign(p),sq=side===W?s:((7-(s>>4))*16+(s&7));mg+=side*(MG[t]+pst(t,sq,false));eg+=side*(EG[t]+pst(t,sq,true));phase+=PH[t]}phase=Math.min(24,phase);let score=Math.trunc((mg*phase+eg*(24-phase))/24);return g.side===W?score:-score}
const TT_SIZE=1<<19,ttKey=new Uint32Array(TT_SIZE),ttMove=new Int32Array(TT_SIZE),ttScore=new Int32Array(TT_SIZE),ttDepth=new Int8Array(TT_SIZE),ttFlag=new Uint8Array(TT_SIZE),killers=Array.from({length:128},()=>[0,0]),historyHeur=new Int32Array(128*128);
function enc(m){return m?m.from|(m.to<<7)|(m.promo<<14)|(m.flags<<18):0}
function dec(n){return {from:n&127,to:(n>>7)&127,promo:(n>>14)&15,flags:(n>>18)&15}}
let nodes,deadline,stop,rootBest,rootDepth,rootStats,profile;
function principalVariation(g,depth){let pv=[],undos=[];for(let i=0;i<depth;i++){let idx=g.hash&(TT_SIZE-1);if(ttKey[idx]!==g.hash||!ttMove[idx])break;let code=dec(ttMove[idx]),m=legal(g).find(x=>x.from===code.from&&x.to===code.to&&x.promo===code.promo);if(!m)break;pv.push(uci(m));undos.push(make(g,m))}for(let i=undos.length-1;i>=0;i--)unmake(g,undos[i]);return pv}
function order(g,ms,ttm,ply){return ms.sort((a,b)=>score(b)-score(a));function score(m){let e=enc(m);if(e===ttm)return 1e8;let victim=(m.flags&2)?P:Math.abs(g.b[m.to]);if(m.flags&1||m.flags&2)return 1e6+VALUE[victim]*16-VALUE[Math.abs(g.b[m.from])]+(m.promo?VALUE[m.promo]:0);if(m.promo)return 9e5+VALUE[m.promo];if(killers[ply]&&killers[ply][0]===e)return 8e5;if(killers[ply]&&killers[ply][1]===e)return 7e5;return historyHeur[m.from*128+m.to]}}
function qsearch(g,alpha,beta,ply){if((++nodes&2047)===0&&performance.now()>deadline){stop=true;return 0}if(g.half>=100||rep(g)||insufficient(g))return 0;let check=attacked(g,king(g,g.side),-g.side),stand=check?-INF:evaluate(g);if(!check){if(stand>=beta)return beta;if(stand>alpha)alpha=stand;if(ply>24)return alpha}let ms=order(g,pseudo(g).filter(m=>check||m.flags&3||m.promo),0,ply),found=false;if(!check&&!ms.length)return alpha;for(const m of ms){let u=make(g,m);if(attacked(g,king(g,-g.side),g.side)){unmake(g,u);continue}found=true;let v=-qsearch(g,-beta,-alpha,ply+1);unmake(g,u);if(stop)return 0;if(v>=beta)return beta;if(v>alpha)alpha=v}return check&&!found?-MATE+ply:alpha}
function search(g,depth,alpha,beta,ply,allowNull=true){if((++nodes&2047)===0&&performance.now()>deadline){stop=true;return 0}if(g.half>=100||rep(g)||insufficient(g))return 0;if(ply>=120)return evaluate(g);let inCheck=attacked(g,king(g,g.side),-g.side);if(inCheck)depth++;if(depth<=0)return qsearch(g,alpha,beta,ply);let orig=alpha,idx=g.hash&(TT_SIZE-1),ttm=ttKey[idx]===g.hash?ttMove[idx]:0;if(ttKey[idx]===g.hash&&ttDepth[idx]>=depth&&ply>0){let s=ttScore[idx];if(Math.abs(s)>MATE-200)s+=s>0?-ply:ply;if(ttFlag[idx]===0)return s;if(ttFlag[idx]===1&&s<=alpha)return s;if(ttFlag[idx]===2&&s>=beta)return s}
if(allowNull&&depth>=3&&!inCheck&&Math.abs(evaluate(g))<MATE-1000&&g.b.some((p,i)=>!(i&0x88)&&Math.abs(p)>P&&Math.abs(p)!==K)){let u={side:g.side,ep:g.ep,hash:g.hash};g.side=-g.side;if(g.ep>=0)g.hash^=ZE[g.ep&7];g.ep=-1;g.hash^=ZS;let v=-search(g,depth-3,-beta,-beta+1,ply+1,false);g.side=u.side;g.ep=u.ep;g.hash=u.hash;if(stop)return 0;if(v>=beta)return beta}
let ms=order(g,legal(g),ttm,ply);if(!ms.length)return inCheck?-MATE+ply:0;let best=-INF,bm=0,count=0;for(const m of ms){let u=make(g,m),givesCheck=attacked(g,king(g,g.side),-g.side),next=depth-1,v;let reduc=(depth>=3&&count>=4&&!(m.flags&3)&&!m.promo&&!inCheck&&!givesCheck)?1:0;if(reduc){v=-search(g,next-1,-alpha-1,-alpha,ply+1);if(v>alpha)v=-search(g,next,-beta,-alpha,ply+1)}else if(count===0)v=-search(g,next,-beta,-alpha,ply+1);else{v=-search(g,next,-alpha-1,-alpha,ply+1);if(v>alpha&&v<beta)v=-search(g,next,-beta,-alpha,ply+1)}unmake(g,u);if(stop)return 0;count++;if(v>best){best=v;bm=enc(m)}if(v>alpha){alpha=v;if(ply===0)rootBest=m;if(!(m.flags&3)){let e=enc(m);if(killers[ply][0]!==e)killers[ply][1]=killers[ply][0],killers[ply][0]=e;historyHeur[m.from*128+m.to]+=depth*depth}}if(alpha>=beta)break}
ttKey[idx]=g.hash;ttMove[idx]=bm;ttScore[idx]=Math.abs(best)>MATE-200?best+(best>0?ply:-ply):best;ttDepth[idx]=depth;ttFlag[idx]=best<=orig?1:best>=beta?2:0;return best}
function uci(m){return squareName(m.from)+squareName(m.to)+(m.promo?" pnbrqk"[m.promo]:"")}
function fromUci(s){let a=parseSquare(s.slice(0,2)),b=parseSquare(s.slice(2,4)),p=s.length>4?({q:Q,r:R,b:BI,n:N}[s[4]]||0):0;return legal(game).find(m=>m.from===a&&m.to===b&&m.promo===p)}
function san(g,m){let t=Math.abs(g.b[m.from]),cap=!!(m.flags&3),s=(m.flags&4)?(m.to>m.from?"O-O":"O-O-O"):(t===P?(cap?String.fromCharCode(97+(m.from&7)):""):({2:"N",3:"B",4:"R",5:"Q",6:"K"}[t]));if(!(m.flags&4)&&t!==P){let peers=legal(g).filter(x=>x.from!==m.from&&x.to===m.to&&Math.abs(g.b[x.from])===t);if(peers.length){let sameFile=peers.some(x=>(x.from&7)===(m.from&7)),sameRank=peers.some(x=>(x.from>>4)===(m.from>>4));s+=!sameFile?String.fromCharCode(97+(m.from&7)):!sameRank?String(1+(m.from>>4)):squareName(m.from)}}if(cap)s+="x";if(!(m.flags&4))s+=squareName(m.to);if(m.promo)s+="="+({5:"Q",4:"R",3:"B",2:"N"}[m.promo]);let u=make(g,m),check=attacked(g,king(g,g.side),-g.side);if(check)s+=legal(g).length?" +":"#";unmake(g,u);return s}
const names=["Rookie","Club Player","Tactician","Strategist","Expert","Candidate","Master","Grandmaster","Super GM","Elite","Legend","Apex"];
const ratings=[400,650,850,1050,1250,1450,1650,1850,2050,2250,2450,2700];
function gameResult(g){let ms=legal(g),check=attacked(g,king(g,g.side),-g.side);if(!ms.length)return {over:true,result:check?(g.side===W?"0-1":"1-0"):"1/2-1/2",reason:check?"checkmate":"stalemate"};if(g.half>=100)return {over:true,result:"1/2-1/2",reason:"50-move rule"};if(rep(g))return {over:true,result:"1/2-1/2",reason:"threefold repetition"};if(insufficient(g))return {over:true,result:"1/2-1/2",reason:"insufficient material"};return {over:false}}
function think(g,bot,budget,report=true){let maxDepth=bot===0?1:Math.min(32,3+Math.floor(bot*2.5));nodes=0;stop=false;deadline=performance.now()+Math.max(20,budget);let best=legal(g)[0]||null,score=evaluate(g),start=performance.now();rootBest=best;for(let d=1;d<=maxDepth;d++){rootDepth=d;rootBest=best;let window=d>=4?40:INF,alpha=d>=4?score-window:-INF,beta=d>=4?score+window:INF,v=search(g,d,alpha,beta,0);if(!stop&&(v<=alpha||v>=beta))v=search(g,d,-INF,INF,0);if(stop)break;if(rootBest)best=rootBest;score=v;let ms=performance.now()-start;if(report)postMessage({type:"info",depth:d,nodes,nps:Math.round(nodes*1000/Math.max(1,ms)),score,move:best?uci(best):null,pv:principalVariation(g,d)});if(Math.abs(score)>MATE-100||performance.now()>=deadline)break}if(bot===0){let candidates=legal(g);best=candidates[Math.floor(Math.random()*candidates.length)]||best}return {move:best,score,nodes}}
let game=loadFen(START),sansas=[],records=[],headers={},mode="pve",over=false,bots=[6,6],forcedResult=null,reviewing=false;
function snapshot(){return {type:"state",fen:fen(game),sansas:sansas.slice(),records:records.slice(),turn:game.side===W?"w":"b",check:attacked(game,king(game,game.side),-game.side),over,header:headers,result:gameResult(game)}}
function finishMove(m){if(!m)return;let before=fen(game),move=uci(m),text=san(game,m);make(game,m);sansas.push(text);records.push({fen:before,afterFen:fen(game),uci:move,san:text});let res=gameResult(game);over=res.over;postMessage({...snapshot(),type:"state",last:text});}
function playBot(bot,budget){if(over)return;let result=think(game,bot,budget);if(result.move)finishMove(result.move);else{over=true;postMessage(snapshot())}}
function parseUciAt(g,s){let from=parseSquare(s.slice(0,2)),to=parseSquare(s.slice(2,4)),promo=s.length>4?({q:Q,r:R,b:BI,n:N}[s[4]]||0):0;return legal(g).find(m=>m.from===from&&m.to===to&&m.promo===promo)}
async function reviewGame(){if(reviewing)return;reviewing=true;let report=[];try{for(let i=0;i<records.length;i++){let record=records[i],g=loadFen(record.fen),level=Math.max(6,Math.min(10,bots[g.side===W?0:1])),budget=650;let best=think(g,level,budget,false),bestMove=best.move,bestSan=bestMove?san(g,bestMove):"",played=parseUciAt(g,record.uci);if(!played)continue;let u=make(g,played),result=gameResult(g),playedScore;if(result.over)playedScore=result.result==="1/2-1/2"?0:result.result===(g.side===W?"0-1":"1-0")?MATE-1:-MATE+1;else playedScore=-think(g,level,450,false).score;unmake(g,u);let loss=Math.max(0,best.score-playedScore),classification=loss<=20?"Best":loss<=60?"Excellent":loss<=120?"Good":loss<=250?"Inaccuracy":loss<=500?"Mistake":"Blunder";report.push({ply:i,san:record.san,bestSan,bestUci:bestMove?uci(bestMove):"",bestScore:best.score,playedScore,loss,classification,fen:record.afterFen});postMessage({type:"review-progress",completed:i+1,total:records.length,results:report.slice()});await new Promise(resolve=>setTimeout(resolve,0))}}finally{reviewing=false;postMessage({type:"review-done",results:report})}}
onmessage=e=>{let d=e.data;if(d.type==="start"){mode=d.mode||"pve";bots=d.bots||[6,6];game=loadFen(d.fen||START);sansas=[];records=[];over=false;reviewing=false;forcedResult=null;headers={Event:"Apex Chess Studio",Site:"Local",Date:new Date().toISOString().slice(0,10).replace(/-/g,"."),Round:"1",White:mode==="bvb"?names[bots[0]]:"Player",Black:names[bots[1]],Result:"*"};postMessage(snapshot())}
else if(d.type==="move"){if(over)return;let m=fromUci(d.move);if(m)finishMove(m);else postMessage({type:"illegal-move"})}
else if(d.type==="bot"){playBot(d.bot||6,d.budget||700)}
else if(d.type==="review"){reviewGame()}
else if(d.type==="bots"){bots=d.bots||bots}
else if(d.type==="pgn"){let result=forcedResult||(gameResult(game).over?gameResult(game).result:"*"),out="";for(const [k,v]of Object.entries({...headers,Result:result}))out+="["+k+" \""+v+"\"]\n";out+="\n";for(let i=0;i<sansas.length;i++)out+=(i%2===0?(Math.floor(i/2)+1)+". ":"")+sansas[i]+" ";out+=result;postMessage({type:"pgn",pgn:out})}
else if(d.type==="hints"){let s=parseSquare(d.square);postMessage({type:"hints",targets:legal(game).filter(m=>m.from===s).map(m=>m.to)})}
else if(d.type==="adjudicate"){forcedResult=d.result;headers.Result=d.result}
else if(d.type==="stop"){stop=true}
};
`;

const BOT_NAMES = ["Rookie", "Club Player", "Tactician", "Strategist", "Expert", "Candidate", "Master", "Grandmaster", "Super GM", "Elite", "Legend", "Apex"];
const BOT_RATINGS = [400, 650, 850, 1050, 1250, 1450, 1650, 1850, 2050, 2250, 2450, 2700];
const CONTROLS = [
  { name: "Hyperbullet", base: 15, inc: 0 },
  { name: "Bullet", base: 60, inc: 0 },
  { name: "Bullet + 1", base: 60, inc: 1 },
  { name: "Blitz", base: 180, inc: 0 },
  { name: "Blitz + 2", base: 180, inc: 2 },
  { name: "Rapid", base: 600, inc: 5 },
  { name: "Classical", base: 1800, inc: 10 },
];
const PIECE_PATHS = {
  K: <><path d="M32 9v17M24 17h16" /><path d="M19 48c4-5 5-10 5-16h16c0 6 1 11 5 16l5 8H14zM13 60h38v5H13zM10 68h44v5H10z" /><path d="M22 30h20" /></>,
  Q: <><path d="M12 29l6 24h28l6-24-11 9-9-18-9 18z" /><circle cx="12" cy="25" r="3" /><circle cx="32" cy="17" r="3" /><circle cx="52" cy="25" r="3" /><path d="M16 57h32v7H16zM12 68h40v5H12z" /></>,
  R: <><path d="M17 25h30v8l-3 20H20l-3-20zM14 19h8v8h-8zM28 19h8v8h-8zM42 19h8v8h-8z" /><path d="M18 57h28v7H18zM13 68h38v5H13z" /></>,
  B: <><path d="M32 15c-10 9-16 17-11 27l-5 11h32l-5-11c5-10-1-18-11-27z" /><path d="M26 23l12 12M18 57h28v7H18zM13 68h38v5H13z" /><circle cx="32" cy="13" r="3" /></>,
  N: <><path d="M17 53c1-11 6-17 16-22l-5-13 9 3 2 7c7 4 11 11 11 25z" /><path d="M29 20l5 7-10-2M18 57h32v7H18zM13 68h38v5H13z" /><circle cx="41" cy="32" r="2" /></>,
  P: <><circle cx="32" cy="24" r="9" /><path d="M25 35c1 6-1 12-5 18h24c-4-6-6-12-5-18zM18 57h28v7H18zM13 68h38v5H13z" /></>,
};
const PIECE_LABEL = { K: "king", Q: "queen", R: "rook", B: "bishop", N: "knight", P: "pawn" };
function ChessPiece({ value, size = 54 }) {
  if (!value) return null;
  const white = value === value.toUpperCase(), type = value.toUpperCase();
  return <svg aria-label={`${white ? "White" : "Black"} ${PIECE_LABEL[type]}`} className={`piece ${white ? "piece-white" : "piece-black"}`} width={size} height={size} viewBox="0 0 64 80" role="img">
    <g stroke="currentColor" strokeWidth="2.2" strokeLinejoin="round" strokeLinecap="round" fill="currentColor">{PIECE_PATHS[type]}</g>
  </svg>;
}
function parseBoard(fen) {
  const rows = fen.split(" ")[0].split("/");
  if (rows.length !== 8) throw new Error("Invalid chess position: expected eight ranks.");
  const cells = rows.flatMap(row => {
    const expanded = [];
    for (const c of row) {
      if (c >= "1" && c <= "8") expanded.push(...Array(+c).fill(""));
      else if ("pnbrqkPNBRQK".includes(c)) expanded.push(c);
      else throw new Error(`Invalid chess position: unexpected board symbol "${c}".`);
    }
    if (expanded.length !== 8) throw new Error("Invalid chess position: each rank must contain eight squares.");
    return expanded;
  });
  if (cells.length !== 64) throw new Error("Invalid chess position: expected 64 squares.");
  return cells;
}
function savePgnFile(pgn) {
  const url = URL.createObjectURL(new Blob([pgn], { type: "application/x-chess-pgn;charset=utf-8" }));
  const link = document.createElement("a");
  link.href = url; link.download = "apex-chess-game.pgn"; link.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}
const coord = (file, rank) => `${"abcdefgh"[file]}${rank + 1}`;
function parseFenInfo(fen) { const p = fen.split(" "); return { turn: p[1], rights: p[2], ep: p[3] }; }
function App() {
  const workerRef = useRef(null), workerUrlRef = useRef(null), frameRef = useRef(0), lastTickRef = useRef(0), lastUiRef = useRef(0), gameEpochRef = useRef(0), reviewActiveRef = useRef(false), botConfigRef = useRef({ single: 6, white: 6, black: 8 }), clockRef = useRef({ w: 0, b: 0, active: null, flagged: false, started: false });
  const [mode, setMode] = useState("pve"), [control, setControl] = useState(3), [bot, setBot] = useState(6), [botWhite, setBotWhite] = useState(6), [botBlack, setBotBlack] = useState(8);
  const [fen, setFen] = useState(""), [moves, setMoves] = useState([]), [records, setRecords] = useState([]), [selected, setSelected] = useState(null), [legalTargets, setLegalTargets] = useState([]);
  const [clocks, setClocks] = useState({ w: 180000, b: 180000 }), [telemetry, setTelemetry] = useState({ depth: 0, nodes: 0, nps: 0, score: 0, pv: [] }), [gameOver, setGameOver] = useState(null);
  const [pgn, setPgn] = useState(""), [copied, setCopied] = useState(false), [series, setSeries] = useState({ games: 0, white: 0, draws: 0, black: 0 }), [orientation, setOrientation] = useState(0);
  const [gameStarted, setGameStarted] = useState(false), [reviewData, setReviewData] = useState(null), [reviewProgress, setReviewProgress] = useState(null), [reviewIndex, setReviewIndex] = useState(-1), [pendingPromotion, setPendingPromotion] = useState(null), [checkSquare, setCheckSquare] = useState(-1), [moveError, setMoveError] = useState("");
  const reviewMode = reviewIndex >= 0 && !!reviewData;
  const visibleFen = reviewMode ? reviewData[reviewIndex]?.fen || fen : fen;
  const board = useMemo(() => parseBoard(visibleFen || "8/8/8/8/8/8/8/8"), [visibleFen]), info = useMemo(() => parseFenInfo(fen || "8/8/8/8/8/8/8/8 w - - 0 1"), [fen]);
  const humanTurn = gameStarted && !reviewMode && mode === "pve" && info.turn === "w";
  const startGame = useCallback((nextMode = mode, nextControl = control, autoStart = false) => {
    const epoch = ++gameEpochRef.current;
    botConfigRef.current = { single: bot, white: botWhite, black: botBlack };
    reviewActiveRef.current = false;
    setReviewData(null); setReviewProgress(null); setReviewIndex(-1);
    if (workerRef.current) workerRef.current.terminate();
    if (workerUrlRef.current) URL.revokeObjectURL(workerUrlRef.current);
    workerUrlRef.current = URL.createObjectURL(new Blob([ENGINE], { type: "text/javascript" }));
    const worker = new Worker(workerUrlRef.current);
    workerRef.current = worker;
    const timeControl = CONTROLS[nextControl], increment = timeControl.inc;
    const initialMs = timeControl.base * 1000;
    clockRef.current = { w: initialMs, b: initialMs, active: null, flagged: false, started: autoStart };
    lastTickRef.current = 0; lastUiRef.current = 0;
    setGameStarted(autoStart); setPendingPromotion(null); setClocks({ w: initialMs, b: initialMs }); setMoves([]); setRecords([]); setFen(""); setSelected(null);
    setLegalTargets([]); setTelemetry({ depth: 0, nodes: 0, nps: 0, score: 0, pv: [] }); setGameOver(null); setPgn(""); setCheckSquare(-1); setMoveError("");
    const requestForMode = (side, ply = 0) => {
      const idx = nextMode === "bvb" ? (side === "w" ? botConfigRef.current.white : botConfigRef.current.black) : botConfigRef.current.single;
      const remaining = clockRef.current[side] || initialMs;
      const movesToGo = remaining > 300000 ? 35 : remaining > 60000 ? 28 : 22;
      const phaseFactor = ply < 40 ? 0.92 : ply > 120 ? 1.15 : 1;
      const strengthFactor = 0.4 + (idx / 11) * 0.95;
      const budget = Math.max(100, Math.min(18000, remaining * 0.28, remaining / movesToGo * phaseFactor * strengthFactor + increment * 800));
      clockRef.current.active = side;
      worker.postMessage({ type: "bot", bot: idx, budget });
    };
    worker.onmessage = event => {
      const d = event.data;
      if (d.type === "hints") { setLegalTargets(d.targets.map(s => (7 - Math.floor(s / 16)) * 8 + (s & 7))); return; }
      if (d.type === "info") { setTelemetry({ depth: d.depth, nodes: d.nodes, nps: d.nps, score: d.score, pv: d.pv || [] }); return; }
      if (d.type === "illegal-move") { setSelected(null); setLegalTargets([]); setMoveError("That move is no longer legal. Choose another square."); return; }
      if (d.type === "pgn") { setPgn(d.pgn); return; }
      if (d.type === "review-progress") { setReviewProgress({ completed: d.completed, total: d.total }); setReviewData(d.results); return; }
      if (d.type === "review-done") { setReviewProgress(null); setReviewData(d.results); setReviewIndex(d.results.length ? d.results.length - 1 : -1); return; }
      if (d.type === "state") {
        if (clockRef.current.flagged) return;
        setFen(d.fen); setMoves(d.sansas); setRecords(d.records || []); setGameOver(d.result.over ? d.result : null);
        const checkedKing = d.check ? (d.turn === "w" ? "K" : "k") : "";
        setCheckSquare(checkedKing ? parseBoard(d.fen).findIndex(piece => piece === checkedKing) : -1);
        if (d.last) setPgn("");
        const whoMoved = d.turn === "w" ? "b" : "w";
        if (d.last) {
          clockRef.current[whoMoved] += increment * 1000;
          clockRef.current.active = null;
          if (d.result.over && nextMode === "bvb") {
            setSeries(s => ({ ...s, games: s.games + 1, white: s.white + (d.result.result === "1-0" ? 1 : 0), black: s.black + (d.result.result === "0-1" ? 1 : 0), draws: s.draws + (d.result.result === "1/2-1/2" ? 1 : 0) }));
            setTimeout(() => { if (epoch === gameEpochRef.current && !reviewActiveRef.current) startGame("bvb", nextControl, true); }, 6500);
          } else if (!d.result.over) {
            const botToMove = nextMode === "bvb" || (nextMode === "pve" && d.turn === "b");
            if (botToMove) setTimeout(() => requestForMode(d.turn, d.sansas.length), 100);
            else clockRef.current.active = d.turn;
          }
        } else if (clockRef.current.started && nextMode === "bvb") setTimeout(() => requestForMode(d.turn, d.sansas.length), 250);
        else if (clockRef.current.started) clockRef.current.active = d.turn;
        setClocks({ w: clockRef.current.w, b: clockRef.current.b });
        if (d.result.over) clockRef.current.active = null;
      }
    };
    worker.onerror = event => {
      console.error("Apex chess worker failed:", event.message);
      clockRef.current.active = null;
      setGameOver({ over: true, reason: "engine error", result: "*" });
    };
    worker.postMessage({ type: "start", mode: nextMode, bots: nextMode === "bvb" ? [botWhite, botBlack] : [0, bot], budget: 700 });
  }, [mode, control, botWhite, botBlack, bot]);
  useEffect(() => { startGame(mode, control); return () => { if (workerRef.current) workerRef.current.terminate(); if (workerUrlRef.current) URL.revokeObjectURL(workerUrlRef.current); cancelAnimationFrame(frameRef.current); }; }, []); // Initial game only.
  useEffect(() => {
    let active = true;
    const tick = now => {
      if (!active) return;
      if (!lastTickRef.current) lastTickRef.current = now;
      const elapsed = now - lastTickRef.current; lastTickRef.current = now;
      const side = clockRef.current.active;
      if (side && clockRef.current.started && !gameOver) {
        clockRef.current[side] = Math.max(0, clockRef.current[side] - elapsed);
        if (clockRef.current[side] === 0) {
          clockRef.current.active = null; clockRef.current.flagged = true;
          const result = side === "w" ? "0-1" : "1-0";
          setGameOver({ over: true, reason: "time", result });
          workerRef.current?.postMessage({ type: "adjudicate", result });
          if (mode === "bvb") {
            setSeries(s => ({ ...s, games: s.games + 1, white: s.white + (result === "1-0" ? 1 : 0), black: s.black + (result === "0-1" ? 1 : 0) }));
            const epoch = gameEpochRef.current;
            setTimeout(() => { if (epoch === gameEpochRef.current && !reviewActiveRef.current) startGame("bvb", control, true); }, 6500);
          }
        }
        if (now - lastUiRef.current >= 100) { lastUiRef.current = now; setClocks({ w: clockRef.current.w, b: clockRef.current.b }); }
      }
      frameRef.current = requestAnimationFrame(tick);
    };
    frameRef.current = requestAnimationFrame(tick);
    return () => { active = false; cancelAnimationFrame(frameRef.current); };
  }, [gameOver, mode, control, startGame]);
  const submitMove = (from, to, promotion = "q") => {
    if (!workerRef.current || !humanTurn || gameOver) return;
    const turnSide = info.turn, piece = board[from];
    if (!piece || (turnSide === "w" ? piece !== piece.toUpperCase() : piece !== piece.toLowerCase())) return;
    const move = coord(from % 8, 7 - Math.floor(from / 8)) + coord(to % 8, 7 - Math.floor(to / 8)) + (Math.floor(from / 8) === (turnSide === "w" ? 1 : 6) && Math.floor(to / 8) === (turnSide === "w" ? 0 : 7) && piece.toLowerCase() === "p" ? promotion : "");
    setMoveError("");
    workerRef.current.postMessage({ type: "move", move });
    setSelected(null); setLegalTargets([]);
  };
  const requestMove = (from, to) => {
    const rank = 7 - Math.floor(to / 8), piece = board[from];
    if (piece?.toLowerCase() === "p" && (rank === 0 || rank === 7)) setPendingPromotion({ from, to, color: piece === piece.toUpperCase() ? "w" : "b" });
    else submitMove(from, to);
  };
  const onSquare = index => {
    if (!humanTurn || gameOver) return;
    const value = board[index], isOwn = value && (info.turn === "w" ? value === value.toUpperCase() : value === value.toLowerCase());
    if (selected !== null && legalTargets.includes(index)) {
      requestMove(selected, index);
    } else if (isOwn) {
      setSelected(index); setLegalTargets([]);
      setMoveError("");
      // The worker is authoritative; candidates are filtered locally from adjacent targets returned via legal hints.
      workerRef.current?.postMessage({ type: "hints", square: coord(index % 8, 7 - Math.floor(index / 8)) });
    } else { setSelected(null); setLegalTargets([]); }
  };
  const reset = () => { setSeries({ games: 0, white: 0, draws: 0, black: 0 }); startGame(mode, control); };
  const beginGame = () => {
    if (!fen || gameOver || clockRef.current.started) return;
    clockRef.current.started = true;
    clockRef.current.active = "w";
    clockRef.current.flagged = false;
    lastTickRef.current = performance.now();
    setGameStarted(true);
    if (mode === "bvb") {
      const base = CONTROLS[control].base * 1000, factor = 0.4 + (botWhite / 11) * 0.95;
      workerRef.current?.postMessage({ type: "bot", bot: botConfigRef.current.white, budget: Math.max(100, Math.min(18000, base * 0.28, base / 35 * 0.92 * factor + CONTROLS[control].inc * 800)) });
    }
  };
  const runReview = () => {
    if (!workerRef.current || !records.length) return;
    reviewActiveRef.current = true;
    setReviewData(null); setReviewProgress({ completed: 0, total: records.length }); setReviewIndex(-1);
    workerRef.current.postMessage({ type: "review" });
  };
  const exportPgn = () => workerRef.current?.postMessage({ type: "pgn" });
  const downloadPgn = () => {
    const result = gameOver?.result || "*";
    const date = new Date().toISOString().slice(0, 10).replace(/-/g, ".");
    const headers = [["Event","Apex Chess Studio"],["Site","Local"],["Date",date],["Round","1"],["White",mode==="bvb"?BOT_NAMES[botWhite]:"Player"],["Black",mode==="bvb"?BOT_NAMES[botBlack]:BOT_NAMES[bot]],["Result",result]];
    const movetext = moves.map((san,index) => (index%2===0?`${Math.floor(index/2)+1}. `:"")+san).join(" ");
    savePgnFile(headers.map(([key,value])=>`[${key} "${value}"]`).join("\n")+"\n\n"+movetext+(movetext?" ":"")+result);
  };
  const copyPgn = async () => { if (!pgn) return; await navigator.clipboard.writeText(pgn); setCopied(true); setTimeout(() => setCopied(false), 1500); };
  const fmt = n => `${Math.floor(n / 60000)}:${String(Math.floor(n / 1000) % 60).padStart(2, "0")}.${Math.floor(n / 100) % 10}`;
  const files = orientation ? [..."hgfedcba"] : [..."abcdefgh"];
  const ranks = orientation ? [0,1,2,3,4,5,6,7] : [7,6,5,4,3,2,1,0];
  const accuracyFor = side => {
    const sideMoves = (reviewData || []).filter(item => item.ply % 2 === (side === "w" ? 0 : 1));
    return sideMoves.length ? Math.max(0, Math.round(100 - sideMoves.reduce((sum, item) => sum + item.loss, 0) / sideMoves.length / 12)) : null;
  };
  const selectedReview = reviewMode ? reviewData[reviewIndex] : null;
  return <div className="apex">
    <style>{`
      *{box-sizing:border-box}body{margin:0;background:#0d1010;color:#e9e9df;font-family:'DM Sans',sans-serif}.apex{min-height:100vh;background:radial-gradient(ellipse at 50% -20%,#263332 0%,#101514 55%,#0b0e0e 100%);padding:24px;color:#e6e8df}.shell{max-width:1280px;margin:0 auto}.top{display:flex;justify-content:space-between;align-items:center;margin-bottom:24px}.brand{display:flex;gap:12px;align-items:center}.logo{width:42px;height:42px;border-radius:12px;background:#d8aa62;color:#121514;display:grid;place-items:center;font-size:25px;box-shadow:0 6px 24px #d8aa6233}.brand h1{font:800 21px 'Playfair Display',serif;letter-spacing:.1px;margin:0}.brand small{display:block;color:#87918a;font-size:10px;letter-spacing:2px;text-transform:uppercase;margin-top:3px}.top-right{display:flex;align-items:center;gap:10px}.live{color:#88bd91;font:500 11px 'DM Mono';letter-spacing:1.2px}.live:before{content:'';display:inline-block;width:7px;height:7px;background:#82cf8c;border-radius:50%;margin-right:8px;box-shadow:0 0 9px #81dc8c}.layout{display:grid;grid-template-columns:minmax(430px,650px) minmax(290px,1fr);gap:24px;align-items:start}.board-wrap{background:#171c1b;border:1px solid #2a3230;border-radius:18px;padding:18px;box-shadow:0 20px 70px #0005}.playerbar{display:flex;justify-content:space-between;align-items:center;padding:4px 3px 13px}.playerid{display:flex;align-items:center;gap:10px}.avatar{height:36px;width:36px;border-radius:50%;display:grid;place-items:center;background:#2c3430;color:#c4c9bd;font-size:18px}.pname{font-weight:700;font-size:13px}.prating{color:#808b83;font:11px 'DM Mono';margin-top:3px}.clock{padding:9px 16px;border-radius:8px;background:#242a28;color:#f0f0e9;font:500 22px 'DM Mono';min-width:100px;text-align:center}.clock.active{background:#d5a85f;color:#151713}.clock.low{color:#f27d68}.board{display:grid;grid-template-columns:repeat(8,1fr);aspect-ratio:1;border:1px solid #3c453f;overflow:hidden;border-radius:4px;user-select:none}.sq{position:relative;display:grid;place-items:center;cursor:pointer;min-width:0}.light{background:#d6d3c4}.dark{background:#718b79}.sq.selected{background:#d4be70}.sq.last:after{content:'';position:absolute;inset:0;background:#e7ca5580;pointer-events:none}.sq.target:before{content:'';position:absolute;width:25%;height:25%;border-radius:50%;background:#21392f88;z-index:1}.sq.capture:before{width:86%;height:86%;background:transparent;border:5px solid #273d3288}.sq:hover{filter:brightness(1.08)}.piece{z-index:2;filter:drop-shadow(0 2px 1px #0005)}.piece-white{color:#f6f2e7;fill:#f4f0e5;stroke:#31332e!important}.piece-black{color:#29332e;fill:#29332e;stroke:#e2e4d8!important}.coords{position:absolute;font:10px 'DM Mono';z-index:3;opacity:.72}.filecoord{bottom:3px;right:4px}.rankcoord{top:3px;left:4px}.light .coords{color:#526a5b}.dark .coords{color:#e1e3d6}.board-bottom{display:flex;justify-content:space-between;color:#78837c;font:10px 'DM Mono';padding:11px 1px 0}.card{background:#171c1b;border:1px solid #2a3230;border-radius:14px;padding:16px;margin-bottom:14px}.cardhead{font-size:11px;color:#869089;letter-spacing:1.3px;font-weight:700;text-transform:uppercase;display:flex;justify-content:space-between;align-items:center;margin-bottom:14px}.tabs{display:grid;grid-template-columns:1fr 1fr;background:#101413;padding:4px;border-radius:9px;gap:4px}.tab{border:0;background:transparent;color:#89928b;padding:9px;border-radius:7px;cursor:pointer;font:600 12px 'DM Sans'}.tab.active{color:#171a17;background:#d6ac68}.field{display:flex;justify-content:space-between;align-items:center;margin:14px 0 0;color:#a6aea5;font-size:12px}.field select{background:#242b28;border:1px solid #343d38;color:#e5e6db;border-radius:6px;padding:7px 9px;min-width:155px;font:12px 'DM Sans';outline:none}.range{width:100%;accent-color:#d6ac68;margin:10px 0 0}.botrating{display:flex;justify-content:space-between;color:#7e8981;font:10px 'DM Mono';margin-top:6px}.botrating strong{color:#d8ad67}.telemetry{display:grid;grid-template-columns:repeat(2,1fr);gap:8px}.metric{background:#101413;border:1px solid #252b29;border-radius:8px;padding:11px}.metric span{display:block;color:#77827a;text-transform:uppercase;font-size:9px;letter-spacing:1.1px}.metric strong{display:block;margin-top:6px;font:500 17px 'DM Mono';color:#e2e2d9}.metric.eval strong{color:#d9af6b}.moves{max-height:210px;overflow:auto;background:#101413;border-radius:8px;padding:7px 10px}.move-line{display:grid;grid-template-columns:33px 1fr 1fr;padding:5px 3px;border-bottom:1px solid #202624;font:12px 'DM Mono';color:#d2d7cd}.move-line:last-child{border:0}.move-num{color:#69756d}.empty{padding:20px;text-align:center;color:#647068;font-size:12px}.actions{display:flex;gap:8px}.btn{flex:1;background:#252d29;border:1px solid #35403a;color:#d9dfd4;border-radius:8px;padding:10px 12px;font:600 11px 'DM Sans';cursor:pointer;transition:.15s}.btn:hover{border-color:#d3a85f;color:#edc783}.btn.primary{background:#d6ac68;color:#171a17;border-color:#d6ac68}.btn:disabled{opacity:.42;cursor:not-allowed}.result{padding:10px;border-radius:8px;background:#282719;color:#e1c47f;font-size:12px;margin-bottom:12px;text-align:center}.series{color:#9ba59a;font:11px 'DM Mono';text-align:center;margin:10px 0 0}.series strong{color:#dfb46b}.pgn{width:100%;resize:vertical;min-height:78px;background:#101413;border:1px solid #252b29;border-radius:7px;color:#bac2b9;padding:9px;font:10px 'DM Mono';margin-top:10px}.foot{color:#59645c;font:10px 'DM Mono';text-align:center;padding:18px}.btnrow{display:flex;gap:7px}.flip{flex:none;padding:9px 11px}.@media(max-width:850px){.layout{grid-template-columns:minmax(0,1fr) 300px;gap:14px}.board-wrap{padding:12px}}@media(max-width:680px){.apex{padding:13px}.layout{grid-template-columns:1fr}.side{display:grid;grid-template-columns:1fr 1fr;gap:10px}.card{margin:0;padding:13px}.controls-card,.moves-card{grid-column:span 2}.board-wrap{padding:10px}.clock{font-size:18px;min-width:84px}.brand h1{font-size:18px}}@media(max-width:400px){.side{display:block}.side .card{margin-bottom:10px}.brand small{font-size:8px}.top-right .live{display:none}}
    `}</style>
    <style>{`
      .layout{grid-template-columns:minmax(0,680px) minmax(300px,1fr);gap:26px}.board-wrap{padding:clamp(10px,2vw,20px)}.board-area{position:relative;width:min(100%,min(72vh,640px));margin-inline:auto}.board{width:100%;height:auto;grid-template-rows:repeat(8,minmax(0,1fr));aspect-ratio:1}.sq{aspect-ratio:1;overflow:hidden}.piece{display:block;width:90%;height:90%;max-height:90%;object-fit:contain;pointer-events:none;filter:drop-shadow(0 2px 2px #0007)}.piece-white{color:#fffdf5;fill:#fffdf5;stroke:#252b26!important;stroke-width:2.7px!important}.piece-black{color:#202722;fill:#202722;stroke:#f5f0df!important;stroke-width:2.7px!important}.sq:focus-visible{outline:3px solid #e7bd77;outline-offset:-3px;z-index:4}.sq.in-check{background:#d94b43!important;box-shadow:inset 0 0 0 4px #a91f1a,inset 0 0 20px #751d1d99}.sq.last:after{background:#e7ca5580}.sq.target:before{background:#263c2d99}.sq.capture:before{border-color:#263c2d99}.move-error{margin-top:9px;padding:8px 10px;border:1px solid #a34a3d;border-radius:7px;background:#351f1d;color:#ffb5a4;font-size:11px}.pv-line{margin-top:9px;padding:8px 10px;border-radius:7px;background:#101413;color:#aab5a8;font:11px 'DM Mono';overflow-wrap:anywhere}.review-accuracies{display:grid;grid-template-columns:1fr 1fr;gap:8px;margin-top:9px}.review-accuracy{padding:9px;border-radius:8px;background:#101413;color:#87938a;font-size:10px}.review-accuracy strong{float:right;color:#e4bd78;font:600 13px 'DM Mono'}.review-nav{display:flex;gap:6px;margin-top:8px}.review-nav .btn{padding:7px}.start-overlay,.promotion-overlay{position:absolute;inset:0;z-index:6;display:grid;place-content:center;justify-items:center;gap:12px;padding:24px;text-align:center;background:#101514c9;backdrop-filter:blur(5px);border:1px solid #ffffff20;border-radius:8px}.start-overlay h2,.promotion-overlay h2{margin:0;color:#f0e8d4;font:700 clamp(21px,4vw,32px)/1.2 'Playfair Display',serif}.start-overlay p,.promotion-overlay p{margin:0;color:#bec6b9;font-size:13px}.start-overlay .btn{flex:none;min-width:170px;padding:13px 22px;font-size:13px}.promotion-options{display:flex;gap:8px}.promotion-options .btn{flex:none;width:62px;height:62px;padding:4px}.board-bottom{align-items:center}.moves{max-height:220px}.review-card{border-color:#725a36}.review-summary{display:flex;justify-content:space-between;align-items:center;gap:10px;padding:12px;background:#101413;border-radius:9px;color:#c5cabb;font-size:12px}.review-score{color:#e6bb72;font:600 20px 'DM Mono'}.review-list{display:grid;gap:4px;max-height:260px;overflow:auto;margin-top:10px}.review-row{display:grid;grid-template-columns:30px minmax(44px,1fr) minmax(74px,1.3fr) auto;align-items:center;gap:8px;width:100%;padding:8px 9px;border:1px solid transparent;border-radius:7px;background:#111615;color:#d9ded3;text-align:left;cursor:pointer;font:11px 'DM Mono'}.review-row:hover,.review-row.active{border-color:#78613c;background:#25261f}.review-row .review-ply{color:#728076}.review-row .review-best{color:#a7b49f}.review-row .review-loss{color:#d8aa62;text-align:right}.review-row .review-loss.good{color:#86c594}.review-progress{color:#d8aa62;font:11px 'DM Mono';padding-top:10px}.pgn{min-height:110px}.game-status{color:#d9b36f;font:10px 'DM Mono';letter-spacing:.08em;text-transform:uppercase}.game-status.ready{color:#94a391}.export-actions{display:grid;grid-template-columns:1fr 1fr;gap:7px}.export-actions .btn{min-width:0;padding:9px 5px}
      @media(max-width:850px){.layout{grid-template-columns:minmax(0,1fr) 300px;gap:14px}.board-area{width:min(100%,70vh)}}@media(max-width:680px){.layout{grid-template-columns:minmax(0,1fr)}.board-area{width:100%;max-width:min(100%,70vh)}.side{display:grid;grid-template-columns:1fr 1fr;gap:10px}.controls-card,.moves-card{grid-column:span 2}}@media(max-width:400px){.review-row{grid-template-columns:24px 44px minmax(50px,1fr) auto;gap:5px;padding:7px 5px}}
    `}</style>
    <div className="shell">
      <header className="top"><div className="brand"><div className="logo">♞</div><div><h1>Apex Chess Studio</h1><small>Pure JavaScript · Local Engine</small></div></div><div className="top-right"><span className="live">ENGINE ONLINE</span></div></header>
      <main className="layout">
        <section>
          <div className="board-wrap">
            <div className="playerbar"><div className="playerid"><div className="avatar">♚</div><div><div className="pname">{mode === "pve" ? BOT_NAMES[bot] : BOT_NAMES[botBlack]}</div><div className="prating">{mode === "pve" ? `${BOT_RATINGS[bot]} Elo · Black` : `${BOT_RATINGS[botBlack]} Elo · Black`}</div></div></div><div className={`clock ${clockRef.current.active === "b" ? "active" : ""} ${clocks.b < 10000 ? "low" : ""}`}>{fmt(clocks.b)}</div></div>
            <div className="board-area"><div className="board">{ranks.map(rank => files.map(file => {
              const fileNo = "abcdefgh".indexOf(file), idx = (7 - rank) * 8 + fileNo, value = board[idx], isLight = (rank + fileNo) % 2 === 1;
              const chosen = selected === idx;
              const reviewedMove = reviewMode ? records[reviewIndex] : records[records.length - 1];
              const lastFrom = reviewedMove ? (8 - +reviewedMove.uci[1]) * 8 + "abcdefgh".indexOf(reviewedMove.uci[0]) : -1;
              const lastTo = reviewedMove ? (8 - +reviewedMove.uci[3]) * 8 + "abcdefgh".indexOf(reviewedMove.uci[2]) : -1;
              const isDraggable = humanTurn && !reviewMode && !!value && value === value.toUpperCase();
              return <div key={`${file}${rank}`} className={`sq ${isLight ? "light" : "dark"} ${chosen ? "selected" : ""} ${idx === lastFrom || idx === lastTo ? "last" : ""} ${idx === checkSquare && !reviewMode ? "in-check" : ""} ${legalTargets.includes(idx) ? (value ? "capture" : "target") : ""}`} onClick={() => onSquare(idx)} onKeyDown={event => { if ((event.key === "Enter" || event.key === " ") && !event.repeat) { event.preventDefault(); onSquare(idx); } }} onDragStart={event => { if (!isDraggable) { event.preventDefault(); return; } event.dataTransfer.setData("text/plain", String(idx)); event.dataTransfer.effectAllowed = "move"; setSelected(idx); }} onDragOver={event => { if (humanTurn && !reviewMode) event.preventDefault(); }} onDrop={event => { event.preventDefault(); const from = Number(event.dataTransfer.getData("text/plain")); if (Number.isInteger(from) && from >= 0 && from < 64) requestMove(from, idx); }} draggable={isDraggable} tabIndex={0} aria-pressed={chosen} aria-label={`${file}${rank + 1}${value ? " " + PIECE_LABEL[value.toUpperCase()] : ""}${legalTargets.includes(idx) ? " legal move" : ""}${idx === checkSquare ? " king in check" : ""}`}>
                {((orientation === 0 && fileNo === 0) || (orientation === 1 && fileNo === 7)) && <span className="coords rankcoord">{rank + 1}</span>}
                {((orientation === 0 && rank === 0) || (orientation === 1 && rank === 7)) && <span className="coords filecoord">{file}</span>}
                <ChessPiece value={value} size={54} />
              </div>;
            }))}</div>
              {!gameStarted && fen && !gameOver && !reviewMode && <div className="start-overlay"><h2>Ready to play?</h2><p>Your clock starts when you choose to begin.</p><button className="btn primary" onClick={beginGame}>Start game</button></div>}
              {pendingPromotion && <div className="promotion-overlay" role="dialog" aria-modal="true" aria-label="Choose promotion"><h2>Promote pawn</h2><p>Choose a piece for your pawn.</p><div className="promotion-options">{["q","r","b","n"].map(piece => <button key={piece} className="btn" aria-label={`Promote to ${({q:"queen",r:"rook",b:"bishop",n:"knight"})[piece]}`} onClick={() => { submitMove(pendingPromotion.from,pendingPromotion.to,piece); setPendingPromotion(null); }}><ChessPiece value={pendingPromotion.color === "w" ? piece.toUpperCase() : piece} size={46} /></button>)}</div></div>}
            </div>
            <div className="board-bottom"><span>0x88 · Iterative deepening · Local only</span><button className="btn flip" onClick={() => setOrientation(o => 1 - o)}>↻ Flip board</button></div>
            {moveError && <div className="move-error" role="status">{moveError}</div>}
            <div className="playerbar" style={{ padding: "13px 3px 0" }}><div className="playerid"><div className="avatar">♟</div><div><div className="pname">{mode === "pve" ? "Player" : BOT_NAMES[botWhite]}</div><div className="prating">{mode === "pve" ? "White" : `${BOT_RATINGS[botWhite]} Elo · White`}</div></div></div><div className={`clock ${clockRef.current.active === "w" ? "active" : ""} ${clocks.w < 10000 ? "low" : ""}`}>{fmt(clocks.w)}</div></div>
          </div>
        </section>
        <aside className="side">
          <div className="card controls-card"><div className="cardhead">Game Setup <span>♜</span></div>
            <div className="tabs"><button className={`tab ${mode === "pve" ? "active" : ""}`} onClick={() => { setMode("pve"); startGame("pve", control); }}>Player vs Bot</button><button className={`tab ${mode === "bvb" ? "active" : ""}`} onClick={() => { setMode("bvb"); startGame("bvb", control); }}>Bot vs Bot</button></div>
            <div className="field"><label>Time control</label><select value={control} onChange={e => { const v = +e.target.value; setControl(v); startGame(mode, v); }}>{CONTROLS.map((c,i) => <option key={i} value={i}>{c.name} · {c.base}s + {c.inc}s</option>)}</select></div>
            {mode === "pve" ? <><div className="field"><label>Engine strength</label><span>{BOT_NAMES[bot]}</span></div><input className="range" type="range" min="0" max="11" value={bot} onChange={e => { const value = +e.target.value; setBot(value); botConfigRef.current.single = value; workerRef.current?.postMessage({ type: "bots", bots: [0, value] }); }} /><div className="botrating"><span>400 ELO</span><strong>{BOT_RATINGS[bot]} ELO</strong><span>2700+</span></div></> : <><div className="field"><label>White engine</label><select value={botWhite} onChange={e => { const value = +e.target.value; setBotWhite(value); botConfigRef.current.white = value; workerRef.current?.postMessage({ type: "bots", bots: [value, botConfigRef.current.black] }); }}>{BOT_NAMES.map((n,i) => <option value={i} key={n}>{n} · {BOT_RATINGS[i]}</option>)}</select></div><div className="field"><label>Black engine</label><select value={botBlack} onChange={e => { const value = +e.target.value; setBotBlack(value); botConfigRef.current.black = value; workerRef.current?.postMessage({ type: "bots", bots: [botConfigRef.current.white, value] }); }}>{BOT_NAMES.map((n,i) => <option value={i} key={n}>{n} · {BOT_RATINGS[i]}</option>)}</select></div><div className="series">Series <strong>{series.white} – {series.draws} – {series.black}</strong> · {series.games} games</div></>}
            <div className="actions" style={{ marginTop: 16 }}><button className="btn primary" onClick={() => startGame(mode, control)}>New Game</button><button className="btn" onClick={reset}>Reset Match</button></div>
          </div>
          <div className="card"><div className="cardhead">Engine Telemetry <span>{mode === "bvb" ? (clockRef.current.active ? "THINKING" : "READY") : (clockRef.current.active === "b" ? "THINKING" : "READY")}</span></div><div className="telemetry">
            <div className="metric"><span>Depth</span><strong>{telemetry.depth}</strong></div><div className="metric"><span>Nodes / sec</span><strong>{telemetry.nps.toLocaleString()}</strong></div><div className="metric"><span>Nodes searched</span><strong>{telemetry.nodes.toLocaleString()}</strong></div><div className="metric eval"><span>Evaluation</span><strong>{telemetry.score > 0 ? "+" : ""}{(telemetry.score / 100).toFixed(2)}</strong></div>
          </div>{telemetry.pv?.length > 0 && <div className="pv-line" aria-label="Engine principal variation">PV · {telemetry.pv.join(" ")}</div>}</div>
          <div className="card moves-card"><div className="cardhead">Move History <span>{moves.length} ply</span></div>{gameOver && <div className="result">{gameOver.reason === "checkmate" ? "Checkmate" : gameOver.reason} · {gameOver.result}</div>}<div className="moves">{moves.length ? Array.from({ length: Math.ceil(moves.length / 2) }, (_,i) => <div className="move-line" key={i}><span className="move-num">{i + 1}.</span><span>{moves[i * 2]}</span><span>{moves[i * 2 + 1] || ""}</span></div>) : <div className="empty">The game is ready. Make your opening move.</div>}</div><div className="export-actions" style={{ marginTop: 10 }}><button className="btn" onClick={exportPgn}>Prepare PGN</button><button className="btn" onClick={downloadPgn}>Download PGN</button><button className="btn" onClick={copyPgn} disabled={!pgn}>{copied ? "Copied" : "Copy PGN"}</button><button className="btn" onClick={runReview} disabled={!gameOver || !records.length || !!reviewProgress}>Review game</button></div>{reviewProgress && <div className="review-progress">Analyzing {reviewProgress.completed}/{reviewProgress.total} moves…</div>}{pgn && <textarea className="pgn" value={pgn} readOnly aria-label="Portable Game Notation" />}</div>
          {reviewData && <div className="card review-card"><div className="cardhead">Game Review <span>{reviewProgress ? "ANALYZING" : "COMPLETE"}</span></div><div className="review-summary"><span>{reviewProgress ? `Analyzed ${reviewProgress.completed} of ${reviewProgress.total} moves` : `${reviewData.length} moves analyzed`}</span><strong className="review-score">{reviewData.length ? Math.max(0,Math.round(100-reviewData.reduce((sum,item)=>sum+item.loss,0)/reviewData.length/12)) : "—"}</strong><button className="btn" onClick={() => setReviewIndex(reviewMode?-1:reviewData.length-1)}>{reviewMode?"Live board":"Final position"}</button></div><div className="review-accuracies"><div className="review-accuracy">White accuracy <strong>{accuracyFor("w") ?? "—"}{accuracyFor("w") !== null ? "%" : ""}</strong></div><div className="review-accuracy">Black accuracy <strong>{accuracyFor("b") ?? "—"}{accuracyFor("b") !== null ? "%" : ""}</strong></div></div>{selectedReview && <div className="review-summary" style={{ marginTop: 9 }}><span>{selectedReview.classification} · {selectedReview.loss} cp lost<br />Best: {selectedReview.bestSan || "—"} ({(selectedReview.bestScore / 100).toFixed(2)}) · Played: {(selectedReview.playedScore / 100).toFixed(2)}</span><strong className="review-score">{selectedReview.san}</strong></div>}<div className="review-nav"><button className="btn" disabled={!reviewMode || reviewIndex <= 0} onClick={() => setReviewIndex(index => Math.max(0, index - 1))}>← Previous</button><button className="btn" disabled={!reviewMode || reviewIndex >= reviewData.length - 1} onClick={() => setReviewIndex(index => Math.min(reviewData.length - 1, index + 1))}>Next →</button></div><div className="review-list">{reviewData.map(item => <button key={item.ply} className={`review-row ${reviewIndex===item.ply?"active":""}`} onClick={() => setReviewIndex(item.ply)}><span className="review-ply">{Math.floor(item.ply/2)+1}{item.ply%2?".":"..."}</span><span>{item.san}</span><span className="review-best">Best: {item.bestSan}</span><span className={`review-loss ${item.loss<60?"good":""}`}>{item.classification} · {item.loss}cp</span></button>)}</div></div>}
          <div className="card"><div className="cardhead">Engine Details</div><div style={{ color: "#909b91", fontSize: 11, lineHeight: 1.8 }}>0x88 move generation · Zobrist hashing · 524,288-entry transposition table · Alpha-beta + quiescence · Killer/history ordering · Null-move pruning · LMR · tapered piece-square evaluation.</div></div>
        </aside>
      </main>
      <div className="foot">APEX CHESS STUDIO · ALL CALCULATION RUNS LOCALLY IN YOUR BROWSER</div>
    </div>
  </div>;
}
export default App;

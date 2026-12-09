
(()=>{'use strict';
const $=id=>document.getElementById(id);
const glyph={K:'♔',Q:'♕',R:'♖',B:'♗',N:'♘',P:'♙',k:'♚',q:'♛',r:'♜',b:'♝',n:'♞',p:'♟'};
const dirs={n:[-33,-31,-18,-14,14,18,31,33],b:[-17,-15,15,17],r:[-16,-1,1,16],q:[-17,-16,-15,-1,1,15,16,17],k:[-17,-16,-15,-1,1,15,16,17]};
const on=i=>i>=0&&i<128&&!(i&0x88), side=p=>!p||p==='.'?0:p===p.toUpperCase()?1:-1;
const sq=i=>'abcdefgh'[i&7]+(8-(i>>4)), idx=s=>(8-+s[1])*16+'abcdefgh'.indexOf(s[0]);
const initial=()=>({b:(()=>{let b=Array(128).fill('.');'rnbqkbnr'.split('').forEach((p,i)=>{b[i]=p;b[16+i]='p';b[96+i]='P';b[112+i]=p.toUpperCase()});return b})(),t:1,c:15,ep:-1,half:0,full:1});
let state=initial(),history=[],sanHistory=[],player='w',flip=false,selected=-1,targets=[],busy=false,started=false,ended=false,timer=null,clocks={w:600000,b:600000},increment=0,lastTick=0,lastMove=null,botTimer=null,botToken=0,gameResult='*',premove=null,botbotMode=false;
function attacked(s,target,by){for(let f=0;f<128;f++){if(!on(f)||side(s.b[f])!==by)continue;let p=s.b[f].toLowerCase();if(p==='p'){if(target===f-16*by-1||target===f-16*by+1)return true;continue}for(let d of(dirs[p]||[])){for(let t=f+d;on(t);t+=d){if(t===target)return true;if(s.b[t]!=='.'||p==='n'||p==='k')break}}}return false}
function king(s,color){return s.b.indexOf(color===1?'K':'k')}
function check(s,color=s.t){return attacked(s,king(s,color),-color)}
function apply(s,m){let [f,t,promo,flag]=m,b=s.b.slice(),piece=b[f],capt=b[t],c=s.c;b[f]='.';b[t]=promo?(s.t===1?promo.toUpperCase():promo):piece;if(flag==='ep')b[t+16*s.t]='.';if(flag==='castle'){let rf=t>f?f+3:f-4,rt=t>f?f+1:f-1;b[rt]=b[rf];b[rf]='.'}if(piece==='K')c&=~3;if(piece==='k')c&=~12;let bits={119:1,112:2,7:4,0:8};if(piece.toLowerCase()==='r')c&=~(bits[f]||0);if(capt.toLowerCase()==='r')c&=~(bits[t]||0);return{b,t:-s.t,c,ep:piece.toLowerCase()==='p'&&Math.abs(t-f)===32?(t+f)/2:-1,half:piece.toLowerCase()==='p'||capt!=='.'||flag==='ep'?0:s.half+1,full:s.full+(s.t===-1?1:0)}}
function pseudo(s){let out=[];for(let f=0;f<128;f++){if(!on(f)||side(s.b[f])!==s.t)continue;let p=s.b[f].toLowerCase(),add=(t,flag='')=>{if(s.b[t].toLowerCase()==='k')return;if(p==='p'&&(t>>4===0||t>>4===7))for(let q of['q','r','b','n'])out.push([f,t,q,flag]);else out.push([f,t,'',flag])};if(p==='p'){let t=f-16*s.t;if(on(t)&&s.b[t]==='.'){add(t);let u=t-16*s.t;if(f>>4===(s.t===1?6:1)&&s.b[u]==='.')add(u)}for(let d of[-1,1]){let u=t+d;if(!on(u))continue;if(side(s.b[u])===-s.t)add(u);else if(u===s.ep&&s.b[u]==='.'&&s.b[u+16*s.t]===(s.t===1?'p':'P'))add(u,'ep')}}else{for(let d of(dirs[p]||[]))for(let t=f+d;on(t);t+=d){if(side(s.b[t])===s.t)break;add(t);if(s.b[t]!=='.'||p==='n'||p==='k')break}let home=s.t===1?116:4,rook=s.t===1?'R':'r',bits=s.t===1?[1,2]:[4,8];if(p==='k'&&f===home&&!check(s)){if((s.c&bits[0])&&s.b[f+3]===rook&&s.b[f+1]==='.'&&s.b[f+2]==='.'&&!attacked(s,f+1,-s.t)&&!attacked(s,f+2,-s.t))add(f+2,'castle');if((s.c&bits[1])&&s.b[f-4]===rook&&s.b[f-1]==='.'&&s.b[f-2]==='.'&&s.b[f-3]==='.'&&!attacked(s,f-1,-s.t)&&!attacked(s,f-2,-s.t))add(f-2,'castle')}}}return out}
function legal(s){return pseudo(s).filter(m=>!check(apply(s,m),s.t))}
function sanFor(s,m){
 let [f,t,promo,flag]=m,p=s.b[f].toLowerCase(),capture=s.b[t]!=='.'||flag==='ep',out='';
 if(flag==='castle')out=t>f?'O-O':'O-O-O';
 else{
  if(p!=='p'){
   out=p.toUpperCase();
   let rivals=legal(s).filter(x=>x[0]!==f&&x[1]===t&&s.b[x[0]].toLowerCase()===p);
   if(rivals.length){
    let sameFile=rivals.some(x=>(x[0]&7)===(f&7)),sameRank=rivals.some(x=>(x[0]>>4)===(f>>4));
    out+=!sameFile?sq(f)[0]:!sameRank?sq(f)[1]:sq(f);
   }
  }else if(capture)out=sq(f)[0];
  out+=(capture?'x':'')+sq(t)+(promo?'='+promo.toUpperCase():'');
 }
 let next=apply(s,m);
 if(check(next))out+=legal(next).length?'+':'#';
 return out;
}
function moveText(m){return sq(m[0])+sq(m[1])+(m[2]||'')}
function evalBoard(s){let vals={p:100,n:320,b:335,r:500,q:900,k:20000},score=0;for(let i=0;i<128;i++){if(!on(i)||s.b[i]==='.')continue;let p=s.b[i],v=vals[p.toLowerCase()];let row=i>>4,col=i&7,center=3.5-(Math.abs(3.5-row)+Math.abs(3.5-col))/2;let bonus=p.toLowerCase()==='p'?(p===p.toUpperCase()?(6-row)*5:(row-1)*5):p.toLowerCase()==='n'||p.toLowerCase()==='b'?center*7:0;score+=(p===p.toUpperCase()?1:-1)*(v+bonus)}return score}

let searchDeadline=0,searchNodes=0,searchTimedOut=false;
const pieceValue={p:100,n:320,b:335,r:500,q:900,k:20000};
function timeCheck(){searchNodes++;if((searchNodes&255)===0&&Date.now()>=searchDeadline)throw 'SEARCH_TIMEOUT'}
function moveOrder(s,moves){
 return moves.sort((a,b)=>{
  const score=m=>{let victim=s.b[m[1]],attacker=s.b[m[0]],v=victim==='.'?(m[3]==='ep'?100:0):pieceValue[victim.toLowerCase()]||0;let aV=pieceValue[attacker.toLowerCase()]||0;return v*10-aV+(m[2]?800:0)};
  return score(b)-score(a)
 })
}
function quiescence(s,alpha,beta,ply,qdepth){
 timeCheck();
 let inCheck=check(s),stand=(s.t===1?1:-1)*evalBoard(s);
 if(!inCheck){if(stand>=beta)return beta;if(stand>alpha)alpha=stand;if(qdepth>=8)return alpha}
 let moves=legal(s);
 if(!moves.length)return inCheck?-30000+ply:(inCheck? -30000+ply:stand);
 if(!inCheck)moves=moves.filter(m=>s.b[m[1]]!=='.'||m[3]==='ep'||m[2]);
 moveOrder(s,moves);
 for(let m of moves){let val=-quiescence(apply(s,m),-beta,-alpha,ply+1,qdepth+1);if(val>=beta)return beta;if(val>alpha)alpha=val}
 return alpha
}
function search(s,depth,alpha,beta,ply){
 timeCheck();
 let moves=legal(s);
 if(!moves.length)return check(s)?-30000+ply:0;
 if(depth<=0)return quiescence(s,alpha,beta,ply,0);
 moveOrder(s,moves);
 let best=-Infinity;
 for(let m of moves){let val=-search(apply(s,m),depth-1,-beta,-alpha,ply+1);if(val>best)best=val;if(val>alpha)alpha=val;if(alpha>=beta)break}
 return best
}
function searchRoot(depth,rootMoves){
 let moves=moveOrder(state,rootMoves.slice()),alpha=-Infinity,beta=Infinity,best=-Infinity,bestMoves=[];
 for(let m of moves){
  timeCheck();
  let score=-search(apply(state,m),depth-1,-beta,-alpha,1);
  if(score>best){best=score;bestMoves=[m]}else if(score===best)bestMoves.push(m);
  if(score>alpha)alpha=score
 }
 return {move:bestMoves[0]||moves[0],bestMoves,score:best}
}
const whiteOpenings=['e2e4','d2d4','c2c4','g1f3','b2b3','f2f4','g2g3','e2e3','b1c3','d2d3'];
const blackReplies={'e2e4':['e7e5','c7c5'],'d2d4':['d7d5','g8f6'],'c2c4':['e7e5','c7c5'],'g1f3':['d7d5','g8f6'],'b2b3':['e7e5','d7d5'],'f2f4':['d7d5','g8f6'],'g2g3':['d7d5','g8f6'],'e2e3':['d7d5','e7e5'],'b1c3':['d7d5','g8f6'],'d2d3':['d7d5','e7e5']};

function openingBotMove(moves){
 if(state.full===1&&state.t===1&&player==='b'){
  let pool=whiteOpenings.map(u=>moves.find(m=>moveText(m)===u)).filter(Boolean);
  if(pool.length){$('bot-speech').textContent='I’m choosing an opening.';$('bot-taunt').textContent='Opening repertoire · White';return pool[Math.floor(Math.random()*pool.length)]}
 }
 if(state.full===1&&state.t===-1&&player==='w'){
  let whiteMove=history[0],pool=(blackReplies[whiteMove]||[]).map(u=>moves.find(m=>moveText(m)===u)).filter(Boolean);
  if(pool.length){$('bot-speech').textContent='I’m choosing an opening.';$('bot-taunt').textContent='Opening repertoire · Black';return pool[Math.floor(Math.random()*pool.length)]}
 }
 return null
}
function thinkBudget(moves,levelOverride){
 let remaining=clocks[state.t===1?'w':'b'],level=Number.isFinite(levelOverride)?levelOverride:+$('level').value;
 // Clock pressure overrides normal thinking time.
 if(remaining<12000)return Math.max(100,remaining*.06);
 if(remaining<30000)return Math.max(250,Math.min(550,remaining*.035));
 if(remaining<60000)return 750;
 if(remaining<90000)return 1000;
 let queens=state.b.filter(p=>p==='q'||p==='Q').length;
 let pieces=state.b.filter(p=>p!=='.').length;
 let complex=check(state)||moves.length>=28||(queens===2&&pieces>=18)||level>=9&&pieces>=20;
 let target=complex?(level>=8?6500:5000):(level>=8?3200:1800);
 return Math.max(1000,Math.min(target,remaining*.12));
}
function stopBotWorker(){let w=window.__manixBotWorker;if(w){try{w.terminate()}catch(e){}try{URL.revokeObjectURL(w.__url)}catch(e){}window.__manixBotWorker=null}}
function makeEngineWorkerSource(){return [
 'const dirs='+JSON.stringify(dirs)+';',
 'const pieceValue='+JSON.stringify(pieceValue)+';',
 'let state=null,searchDeadline=0,searchNodes=0;',
 'const on='+on.toString()+';',
 'const side='+side.toString()+';',
 attacked.toString(),king.toString(),check.toString(),apply.toString(),pseudo.toString(),legal.toString(),evalBoard.toString(),timeCheck.toString(),moveOrder.toString(),quiescence.toString(),search.toString(),searchRoot.toString(),
 `onmessage=function(ev){state=ev.data.state;searchDeadline=Date.now()+ev.data.budget;searchNodes=0;let moves=legal(state),best=moves[0]||null,depth=1,maxDepth=ev.data.maxDepth;for(;depth<=maxDepth&&Date.now()<searchDeadline;depth++){try{let result=searchRoot(depth,moves);if(result.move)best=result.move;postMessage({done:false,move:best,depth:depth,nodes:searchNodes})}catch(err){if(err!=='SEARCH_TIMEOUT')postMessage({error:String(err)});break}}postMessage({done:true,move:best,depth:Math.min(depth,maxDepth),nodes:searchNodes})}`
 ].join('\n')}
function chooseBotMoveMain(done,moves,budget,level){let bestMove=moves[0],maxDepth=level<=2?5:level<=5?7:level<=8?9:11,depth=1;searchDeadline=Date.now()+budget;searchNodes=0;function iterate(){if(ended||!started){done(null);return}if(Date.now()>=searchDeadline||depth>maxDepth){done(bestMove);return}try{let result=searchRoot(depth,moves);if(result.move)bestMove=result.move;$('status').textContent='I.M.Nafees3 Engine thinking · depth '+depth+' · '+Math.round(searchNodes/1000)+'k nodes';depth++;setTimeout(iterate,0)}catch(e){if(e!=='SEARCH_TIMEOUT')console.error(e);done(bestMove)}}setTimeout(iterate,0)}
function chooseBotMove(done){
 const moves=legal(state);
 if(!moves.length){done(null);return}
 const level=botbotMode?+(state.t===1?$('white-bot-level').value:$('black-bot-level').value):+$('level').value;
 const fen=positionFEN();
 const remaining=clocks[state.t===1?'w':'b'];
 let moveTime=thinkBudget(moves,level);
 // Respect the requested minimum think time, while leaving time for the clock.
 if(remaining>30000) moveTime=Math.max(1000,moveTime);
 moveTime=Math.min(moveTime,Math.max(100,remaining-250));
 const skill=[0,0,2,4,6,8,10,12,14,17,20][level] ?? 10;
 let worker=null, finished=false, ready=false, searchStarted=false;
 const finish=(uci)=>{
   if(finished)return;
   finished=true;
   clearTimeout(timeout);
   try{worker&&worker.terminate()}catch(e){}
   if(window.__manixBotWorker===worker)window.__manixBotWorker=null;
   const m=uci&&moves.find(x=>moveText(x).toLowerCase()===uci.slice(0,4).toLowerCase() &&
      (!x[2] || x[2].toLowerCase()===((uci[4]||'q').toLowerCase())));
   if(m){done(m);return}
   $('status').textContent='Stockfish could not return a legal move. Check the engine files and hosting path.';
   done(null);
 };
 const timeout=setTimeout(()=>finish(null),Math.max(8000,moveTime+7000));
 try{
   // Keep the JS and WASM files in the same directory as this HTML page.
   worker=new Worker('./stockfish-19-lite-single.js');
   window.__manixBotWorker=worker;
   worker.onmessage=(event)=>{
     const line=typeof event.data==='string'?event.data:String(event.data||'');
     if(line.includes('uciok')&&!ready){
       ready=true;
       worker.postMessage('setoption name Skill Level value '+skill);
       worker.postMessage('isready');
       return;
     }
     if(line.includes('readyok')&&ready&&!searchStarted){
       searchStarted=true;
       worker.postMessage('position fen '+fen);
       worker.postMessage('go movetime '+Math.max(100,Math.floor(moveTime)));
       $('status').textContent='Stockfish 19 Lite is thinking…';
       return;
     }
     if(line.startsWith('bestmove ')){
       const token=line.trim().split(/\s+/)[1];
       finish(token==='(none)'||token==='0000'?null:token);
     }
   };
   worker.onerror=()=>finish(null);
   worker.postMessage('uci');
 }catch(error){
   finish(null);
 }
}
function updateMaterial(){let v={p:1,n:3,b:3,r:5,q:9},sum=0;for(let p of state.b){if(p==='.'||p.toLowerCase()==='k')continue;sum+=(p===p.toUpperCase()?1:-1)*(v[p.toLowerCase()]||0)}let msg=sum===0?'Equal':sum>0?'White +'+sum:'Black +'+Math.abs(sum);let el=$('material-line');if(el)el.textContent='Material balance: '+msg}
function positionFEN(){let rows=[];for(let r=0;r<8;r++){let row='',empty=0;for(let c=0;c<8;c++){let p=state.b[r*16+c];if(p==='.')empty++;else{if(empty)row+=empty;empty=0;row+=p}}if(empty)row+=empty;rows.push(row)}let castle='';if(state.c&1)castle+='K';if(state.c&2)castle+='Q';if(state.c&4)castle+='k';if(state.c&8)castle+='q';return rows.join('/')+' '+(state.t===1?'w':'b')+' '+(castle||'-')+' '+(state.ep>=0?sq(state.ep):'-')+' '+state.half+' '+state.full}
function safeCopy(text){if(navigator.clipboard&&navigator.clipboard.writeText)return navigator.clipboard.writeText(text);let a=document.createElement('textarea');a.value=text;document.body.append(a);a.select();let ok=false;try{ok=document.execCommand('copy')}catch(e){}a.remove();return ok?Promise.resolve():Promise.reject(new Error('Clipboard unavailable'))}
function hintMove(){if(!started||ended||busy||state.t!==(player==='w'?1:-1)){$('tool-status').textContent='Hint is available on your turn.';return}let fenBefore=positionFEN();window.__manixHint=null;$('tool-status').textContent='Finding a useful move…';$('status').textContent='Hint engine is analysing…';chooseBotMove(m=>{if(!m||ended||fenBefore!==positionFEN())return;window.__manixHint=[m[0],m[1]];render();let n=sanFor(state,m);$('tool-status').textContent='Hint: '+n+' ('+moveText(m)+')';$('status').textContent='Hint: consider '+n+'. The highlighted square is the suggested destination.'})}
function saveCurrentGame(){try{localStorage.setItem('manixam-chess-save-v1',JSON.stringify({history,player,flip,clocks,increment,gameResult,ended,mode:$('game-mode').value,level:$('level').value,control:$('mode').value}));$('tool-status').textContent='Game saved on this device.'}catch(e){$('tool-status').textContent='Could not save in this browser.'}}
function restoreSavedGame(){try{let raw=localStorage.getItem('manixam-chess-save-v1');if(!raw){$('tool-status').textContent='No saved game found.';return}let d=JSON.parse(raw);stopBotWorker();stopTimer();botToken++;clearTimeout(botTimer);state=initial();history=[];sanHistory=[];for(let u of d.history||[]){let m=legal(state).find(x=>moveText(x)===u);if(!m)throw Error('Invalid saved move');history.push(u);sanHistory.push(sanFor(state,m));state=apply(state,m)}player=d.player||'w';flip=!!d.flip;clocks=d.clocks||{w:600000,b:600000};increment=d.increment||0;gameResult=d.gameResult||'*';ended=!!d.ended;started=true;busy=false;$('color').value=player;$('level').value=d.level||'5';$('game-mode').value=d.mode==='botbot'?'botbot':'normal';document.body.classList.add('playing');$('match-dock').classList.remove('hidden');$('game-end-overlay').classList.toggle('hidden',!ended);if(ended){$('game-end-result').textContent=gameResult;$('game-end-message').textContent='Saved match restored.';$('pgn-dock').classList.remove('hidden')}else{runTimer();if(botbotMode){scheduleBot()}else if(!window.__imnOnline){if(state.t===(player==='w'?1:-1)){if(premove)executePremove()}else scheduleBot()}}render();$('tool-status').textContent='Saved game restored.'}catch(e){$('tool-status').textContent='Saved game could not be restored.'}}
function playSound(freq=620,duration=.07){if(!settingsState.sound||window.__manixSoundOff)return;try{let C=window.AudioContext||window.webkitAudioContext;if(!C)return;let c=window.__manixAudio||(window.__manixAudio=new C()),o=c.createOscillator(),g=c.createGain();o.frequency.value=freq;g.gain.value=.035;o.connect(g);g.connect(c.destination);o.start();o.stop(c.currentTime+duration)}catch(e){}}
function statusText(){let ms=legal(state);if(!ms.length)return check(state)?'Checkmate! '+(state.t===1?'Black':'White')+' wins.':'Draw — stalemate.';if(state.half>=100)return'Draw available — 50-move rule.';return(state.t===1?'White':'Black')+' to move'+(check(state)?' · Check':'')+'.'}
const settingsState={premoves:true,autoQueen:true,lastMove:true,legal:true,coords:true,sound:true,animation:true,theme:'classic',pieces:'staunton',appearance:'dark'};let pendingPromotion=null;
function loadSettings(){try{Object.assign(settingsState,JSON.parse(localStorage.getItem('nafees-chess-settings-v1')||'{}'))}catch(e){};for(const [k,id] of Object.entries({premoves:'setting-premoves',autoQueen:'setting-autoqueen',lastMove:'setting-lastmove',legal:'setting-legal',coords:'setting-coords',sound:'setting-sound',animation:'setting-animation'})){const e=$(id);if(e)e.checked=!!settingsState[k]}for(const [k,id] of Object.entries({theme:'setting-theme',pieces:'setting-pieces',appearance:'setting-appearance'})){const e=$(id);if(e)e.value=settingsState[k]||'classic'}applySettings()}
function saveSettings(){localStorage.setItem('nafees-chess-settings-v1',JSON.stringify(settingsState));applySettings();$('settings-status').textContent='Saved.';setTimeout(()=>$('settings-status').textContent='Settings save automatically on this device.',1200)}
function applySettings(){document.body.classList.toggle('hide-last-move',!settingsState.lastMove);document.body.classList.toggle('no-legal',!settingsState.legal);document.body.classList.toggle('hide-coords',!settingsState.coords);document.body.classList.toggle('flat-pieces',settingsState.pieces==='flat');const b=$('board');if(b)b.className='board theme-'+settingsState.theme;window.__manixSoundOff=!settingsState.sound;document.body.dataset.appearance=settingsState.appearance;document.body.classList.toggle('light-appearance',settingsState.appearance==='light');}
function setupSettings(){for(const [k,id] of Object.entries({premoves:'setting-premoves',autoQueen:'setting-autoqueen',lastMove:'setting-lastmove',legal:'setting-legal',coords:'setting-coords',sound:'setting-sound',animation:'setting-animation',theme:'setting-theme',pieces:'setting-pieces',appearance:'setting-appearance'})){const e=$(id);if(!e)continue;e.addEventListener('change',()=>{settingsState[k]=e.type==='checkbox'?e.checked:e.value;saveSettings();render()})}loadSettings();}
function render(){let board=$('board');board.innerHTML='';let rows=flip?[7,6,5,4,3,2,1,0]:[0,1,2,3,4,5,6,7],cols=flip?[7,6,5,4,3,2,1,0]:[0,1,2,3,4,5,6,7];for(let r of rows)for(let c of cols){let i=r*16+c,s=sq(i),p=state.b[i],el=document.createElement('div');el.className='square '+((r+c)%2===0?'light':'dark');if(selected===i)el.classList.add('selected');if(lastMove&&(lastMove[0]===i||lastMove[1]===i)&&settingsState.lastMove)el.classList.add('last');if(window.__manixHint&&(window.__manixHint[0]===i))el.classList.add('hint-from');if(window.__manixHint&&(window.__manixHint[1]===i))el.classList.add('hint-to');if(targets.includes(i)&&settingsState.legal)el.classList.add('legal');if(targets.includes(i)&&p!=='.'&&settingsState.legal)el.classList.add('capture');if(settingsState.coords&&((!flip&&c===0)||(flip&&c===7))){let co=document.createElement('span');co.className='coord';co.textContent=8-r;el.append(co)}if(p!=='.'){let pe=document.createElement('span');pe.className='piece '+(side(p)===1?'w':'b');pe.textContent=glyph[p];el.append(pe)}el.addEventListener('click',()=>clickSquare(i));board.append(el)}$('files').innerHTML=settingsState.coords?(flip?'hgfedcba':'abcdefgh').split('').map(x=>'<span>'+x+'</span>').join(''):'';$('turn-label').textContent=ended?'Game over':(state.t===1?'White':'Black')+' to move';$('count').textContent=history.length+' plies';$('moves').innerHTML=history.length?history.map((m,i)=>'<div class="move-row"><span>'+(Math.floor(i/2)+1)+'.</span><span>'+(i%2===0?m:'')+'</span><span>'+(i%2===1?m:'')+'</span></div>').join(''):'Moves will appear here.';$('moves').scrollTop=$('moves').scrollHeight;updateClocks();updateMaterial();if(ended)$('status').textContent=statusText()}
function clickSquare(i){if(!started||ended)return;const ownTurn=state.t===(player==='w'?1:-1);if(botbotMode)return;if(busy&&!(!ownTurn&&settingsState.premoves))return;if(!ownTurn&&!settingsState.premoves)return;let view=state;if(!ownTurn)view={...state,t:player==='w'?1:-1};const moves=legal(view);if(selected>=0&&targets.includes(i)){let moving=view.b[selected];if(!ownTurn){premove={from:selected,to:i};$('status').textContent='Premove queued.';selected=-1;targets=[];render();return}let choices=moves.filter(x=>x[0]===selected&&x[1]===i);if(moving.toLowerCase()==='p'&&(i>>4===0||i>>4===7)){if(settingsState.autoQueen){let m=choices.find(x=>x[2]==='q');if(m)play(m)}else{pendingPromotion={from:selected,to:i};$('promotion-overlay').classList.remove('hidden')}}else{let m=choices.find(x=>!x[2]);if(m)play(m)}return}if(side(view.b[i])===(view.t)){selected=i;targets=moves.filter(m=>m[0]===i).map(m=>m[1])}else{selected=-1;targets=[]}render()}
function positionKey(s){return s.b.join('')+' '+s.t+' '+s.c+' '+s.ep}
function isThreefold(){const target=positionKey(state);let temp=initial(),count=positionKey(temp)===target?1:0;for(const u of history){const m=legal(temp).find(x=>moveText(x)===u);if(!m)break;temp=apply(temp,m);if(positionKey(temp)===target)count++;if(count>=3)return true}return false}
function isInsufficientMaterial(){const pieces=[];for(let i=0;i<128;i++){if(!on(i))continue;const p=state.b[i];if(p!=='.'&&p.toLowerCase()!=='k')pieces.push({p:p.toLowerCase(),square:i})}if(!pieces.length)return true;if(pieces.length===1&&['b','n'].includes(pieces[0].p))return true;if(pieces.every(x=>x.p==='b')){const colors=pieces.map(x=>((x.square>>4)+(x.square&7))%2);return colors.every(x=>x===colors[0])}return false}
function executePremove(){if(!premove||ended||state.t!==(player==='w'?1:-1))return;const q=premove;premove=null;const m=legal(state).find(x=>x[0]===q.from&&x[1]===q.to&&(!x[2]||x[2]==='q'));if(m)play(m);else $('status').textContent='Premove cancelled — move is no longer legal.'}
function finishGame(result,message){if(ended)return;if(window.__imnOnline&&!window.__imnOnlineRemoteEnding&&window.__imnOnlineFinishCallback){try{window.__imnOnlineFinishCallback(result)}catch(e){console.warn('Online result sync failed',e)}}stopBotWorker();ended=true;gameResult=result;busy=false;botToken++;stopTimer();clearTimeout(botTimer);$('status').textContent=message;$('pgn-dock').classList.remove('hidden');render();updatePGN();$('game-end-message').textContent=message;$('game-end-result').textContent=result;$('game-end-overlay').classList.remove('hidden');window.dispatchEvent(new CustomEvent('imn-game-finished',{detail:{result,message,pgn:buildPGN(),gameType:window.__imnGameType||'player-vs-bot',playerColor:player}}));}
function play(m){window.__manixHint=null;playSound(700,.045);let old=state,notation=sanFor(state,m),uci=moveText(m),wasUser=old.t===(player==='w'?1:-1);state=apply(state,m);history.push(uci);sanHistory.push(notation);lastMove=[m[0],m[1]];try{localStorage.setItem('manixam-chess-autosave-v1',JSON.stringify({history,player,clocks,increment}))}catch(e){}selected=-1;targets=[];clocks[old.t===1?'w':'b']+=increment;$('bot-speech').textContent=wasUser?'Your move is on the board.':'I have made my move.';$('bot-taunt').textContent=check(state)?'Check! Let’s see your answer.':'The game is getting interesting.';render();if(window.__imnOnline&&wasUser){try{window.__imnOnlineMoveCallback?.(uci)}catch(e){console.warn('Online move sync failed',e)}}let remain=legal(state);if(!remain.length){finishGame(check(state)?(state.t===1?'0-1':'1-0'):'1/2-1/2',check(state)?'Checkmate! Game over.':'Draw — stalemate.');return}if(state.half>=100){finishGame('1/2-1/2','Draw — 50-move rule.');return}if(isThreefold()){finishGame('1/2-1/2','Draw — threefold repetition.');return}if(isInsufficientMaterial()){finishGame('1/2-1/2','Draw — insufficient material.');return}if(botbotMode){scheduleBot()}else if(!window.__imnOnline){if(state.t===(player==='w'?1:-1)){if(premove)executePremove()}else scheduleBot()}}
function scheduleBot(){let token=++botToken;busy=true;$('status').textContent='I.M.Nafees3 Engine is thinking…';render();botTimer=setTimeout(()=>{if(ended||!started||token!==botToken)return;chooseBotMove(m=>{if(token!==botToken||ended||!started)return;busy=false;if(m)play(m);else finishGame('*','No legal move available. Game ended.')})},0)}
function fmt(ms){let n=Math.max(0,Math.ceil(ms/1000));return Math.floor(n/60)+':'+String(n%60).padStart(2,'0')}
function updateClocks(){$('white-clock').textContent=fmt(clocks.w);$('black-clock').textContent=fmt(clocks.b);$('white-clock').setAttribute('aria-label','White clock '+fmt(clocks.w));$('black-clock').setAttribute('aria-label','Black clock '+fmt(clocks.b));$('white-clock').classList.toggle('active',started&&!ended&&state.t===1);$('black-clock').classList.toggle('active',started&&!ended&&state.t===-1)}
function stopTimer(){if(timer){clearInterval(timer);timer=null}}
function runTimer(){stopTimer();lastTick=Date.now();timer=setInterval(()=>{if(!started||ended)return;let now=Date.now();clocks[state.t===1?'w':'b']-=now-lastTick;lastTick=now;if(clocks[state.t===1?'w':'b']<=0){clocks[state.t===1?'w':'b']=0;finishGame(state.t===1?'0-1':'1-0',(state.t===1?'White':'Black')+' ran out of time.')}updateClocks()},200)}
function settings(){let v=$('mode').value;if(v==='custom')return[Math.max(1,+$('mins').value||10),Math.max(0,+$('inc').value||0)];return v.split(',').map(Number)}
function newGame(preserveOnline=false){if(window.history.state?.imnOptions){window.history.replaceState({imnPage:'play',imnMatch:true},'','#match')}else if(!window.history.state?.imnMatch)window.history.pushState({imnPage:'play',imnMatch:true},'','#match');if(!preserveOnline)window.__IMNOnline?.stop();stopBotWorker();window.__manixHint=null;$('game-end-overlay').classList.add('hidden');document.body.classList.add('playing');$('play-panel').classList.remove('hidden');$('pgn-panel').classList.add('hidden');$('match-dock').classList.remove('hidden');$('pgn-dock').classList.add('hidden');document.body.classList.remove('options-open');stopTimer();botToken++;clearTimeout(botTimer);state=initial();history=[];sanHistory=[];lastMove=null;selected=-1;targets=[];busy=false;ended=false;started=true;gameResult='*';player=$('color').value;botbotMode=$('game-mode').value==='botbot';premove=null;flip=player==='b';let [m,inc]=settings();clocks={w:m*60000,b:m*60000};increment=inc*1000;let ratings=[0,'Beginner','Casual','Club','Intermediate','Club','Strong','Advanced','Expert','Master','Maximum'];if(botbotMode){$('bot-rating').textContent='A '+$('white-bot-level').value+' / B '+$('black-bot-level').value;$('bot-label').textContent='White: '+$('white-bot-name').value+' · Level '+$('white-bot-level').value+' | Black: '+$('black-bot-name').value+' · Level '+$('black-bot-level').value;}else{$('bot-rating').textContent=ratings[+$('level').value];$('bot-label').textContent='Level '+$('level').value+' · Stockfish 19 Lite';}$('you-label').textContent=botbotMode?'Computer vs Computer':'Playing as '+(player==='w'?'White':'Black');render();$('status').textContent=botbotMode?'Computer vs Computer started.':'Game started. Your move!';runTimer();if(botbotMode||player==='b'&&!window.__imnOnline)scheduleBot()}
$('mode').addEventListener('change',()=>$('custom').classList.toggle('hidden',$('mode').value!=='custom'));
function syncBotbotSettings(){const on=$('game-mode').value==='botbot';$('botbot-settings').classList.toggle('hidden',!on);$('botbot-settings').setAttribute('aria-hidden',String(!on));}
$('game-mode').addEventListener('change',syncBotbotSettings);syncBotbotSettings();
$('start').addEventListener('click',()=>{syncBotbotSettings();window.__imnGameType=$('game-mode').value==='botbot'?'bot-vs-bot':'player-vs-bot';window.__imnOnline=false;newGame()});
function openOptions(){if(document.body.classList.contains('options-open'))return;document.body.classList.add('options-open');window.history.pushState({imnPage:'play',imnMatch:true,imnOptions:true},'','#play-options')}
function closeOptions(){if(!document.body.classList.contains('options-open'))return;document.body.classList.remove('options-open');if(window.history.state?.imnOptions)window.history.back()}
$('leave-match').addEventListener('click',()=>{if(document.body.classList.contains('options-open'))closeOptions();else openOptions()});
$('close-options').addEventListener('click',closeOptions);
$('restart').addEventListener('click',newGame);
$('undo').addEventListener('click',()=>{if(window.__imnOnline){$('tool-status').textContent='Undo is only available in computer games.';return}if(!started||!history.length)return;stopBotWorker();stopTimer();botToken++;clearTimeout(botTimer);busy=false;let count=history.length>=2?2:1;while(count--&&history.length){history.pop();sanHistory.pop()}let all=history.slice();state=initial();history=[];let rebuiltSan=[];lastMove=null;for(let token of all){let m=legal(state).find(x=>moveText(x)===token);if(m){rebuiltSan.push(sanFor(state,m));state=apply(state,m);history.push(token)}}sanHistory=rebuiltSan;ended=false;gameResult='*';$('pgn-dock').classList.add('hidden');selected=-1;targets=[];render();lastTick=Date.now();runTimer();$('status').textContent='Last turn undone.';if(botbotMode){scheduleBot()}else if(!window.__imnOnline){if(state.t===(player==='w'?1:-1)){if(premove)executePremove()}else scheduleBot()}});
$('flip').addEventListener('click',()=>{flip=!flip;render()});$('resign').addEventListener('click',()=>{if(!started||ended)return;if(!window.confirm('Are you sure you want to resign?'))return;if(window.__imnOnline){window.__imnOnlineResignCallback?.();return}finishGame(player==='w'?'0-1':'1-0','You resigned. Bot wins.');});
$('level').addEventListener('change',()=>{let r=[0,800,1000,1200,1400,1600,1800,2000,2200,2400,2500];$('bot-rating').textContent=r[+$('level').value];$('bot-label').textContent='Level '+$('level').value+' · Stockfish 19 Lite'});
function buildPGN(){
 const date=new Date(),dateTag=date.getFullYear()+'.'+String(date.getMonth()+1).padStart(2,'0')+'.'+String(date.getDate()).padStart(2,'0');
 const white=botbotMode?($('white-bot-name').value+' · Level '+$('white-bot-level').value):(player==='w'?'I.M.Nafees3 Engine':'I.M.Nafees3 Chess Bot');
 const black=botbotMode?($('black-bot-name').value+' · Level '+$('black-bot-level').value):(player==='b'?'I.M.Nafees3 Engine':'I.M.Nafees3 Chess Bot');
 const result=gameResult;
 let body=[];
 for(let i=0;i<sanHistory.length;i++){if(i%2===0)body.push((Math.floor(i/2)+1)+'. '+sanHistory[i]);else body[body.length-1]+=' '+sanHistory[i]}
 let movetext=body.join(' ')+(body.length?' ':'')+result;
 $('pgn-meta').textContent=history.length+' half-moves · '+(ended?'Game finished':'Game in progress')+' · Result: '+result;
 return '[Event "I.M.Nafees3 Chess"]\n[Site "I.M.Nafees3 Chess Offline"]\n[Date "'+dateTag+'"]\n[Round "-"]\n[White "'+white+'"]\n[Black "'+black+'"]\n[Result "'+result+'"]\n\n'+movetext;
}
function updatePGN(){$('pgn-text').value=buildPGN()}
function showTab(which){let isPGN=which==='pgn';$('play-panel').classList.toggle('hidden',isPGN);$('pgn-panel').classList.toggle('hidden',!isPGN);$('play-tab').classList.toggle('active',!isPGN);$('pgn-tab').classList.toggle('active',isPGN);if(isPGN)updatePGN()}
$('play-tab').addEventListener('click',()=>showTab('play'));
$('pgn-tab').addEventListener('click',()=>showTab('pgn'));
$('back-to-game').addEventListener('click',()=>{showTab('play');if(started){document.body.classList.add('playing');$('match-dock').classList.remove('hidden')}});
$('refresh-pgn').addEventListener('click',updatePGN);
$('copy-pgn').addEventListener('click',async()=>{updatePGN();let text=$('pgn-text').value;try{await navigator.clipboard.writeText(text);$('copy-pgn').textContent='Copied ✓';setTimeout(()=>$('copy-pgn').textContent='Copy PGN',1500)}catch(e){$('pgn-text').focus();$('pgn-text').select();try{document.execCommand('copy');$('copy-pgn').textContent='Copied ✓'}catch(_){$('copy-pgn').textContent='Select & Copy'}setTimeout(()=>$('copy-pgn').textContent='Copy PGN',1800)}});
$('end-copy-pgn').addEventListener('click',async()=>{updatePGN();let value=$('pgn-text').value;try{await navigator.clipboard.writeText(value);$('end-copy-pgn').textContent='Copied ✓';}catch(e){let area=$('pgn-text');area.focus();area.select();try{document.execCommand('copy');$('end-copy-pgn').textContent='Copied ✓'}catch(_){$('end-copy-pgn').textContent='Select PGN below'} }});
$('end-new-game').addEventListener('click',()=>{window.__imnGameType=botbotMode?'bot-vs-bot':'player-vs-bot';window.__imnOnline=false;newGame()});
$('end-home').addEventListener('click',()=>{document.body.classList.remove('playing');$('match-dock').classList.add('hidden');$('game-end-overlay').classList.add('hidden');window.__nafeesGoPage?.('home')});
$('end-review').addEventListener('click',()=>{updatePGN();$('analysis-pgn').value=$('pgn-text').value;document.body.classList.remove('playing');$('match-dock').classList.add('hidden');$('game-end-overlay').classList.add('hidden');window.__nafeesGoPage?.('analysis');$('analysis-load')?.click()});
$('end-rematch').addEventListener('click',()=>{if(window.__imnOnline){window.__nafeesRematch?.();return}window.__imnGameType=botbotMode?'bot-vs-bot':'player-vs-bot';newGame()});
$('promotion-overlay').querySelectorAll('[data-promo]').forEach(btn=>btn.addEventListener('click',()=>{if(!pendingPromotion)return;const q=btn.dataset.promo,m=legal(state).find(x=>x[0]===pendingPromotion.from&&x[1]===pendingPromotion.to&&x[2]===q);pendingPromotion=null;$('promotion-overlay').classList.add('hidden');if(m)play(m)}));

$('copy-fen').addEventListener('click',()=>safeCopy(positionFEN()).then(()=>$('tool-status').textContent='FEN copied.').catch(()=>$('tool-status').textContent='Copy failed; select FEN manually: '+positionFEN()));
$('download-pgn').addEventListener('click',()=>{updatePGN();let blob=new Blob([$('pgn-text').value],{type:'application/x-chess-pgn'}),url=URL.createObjectURL(blob),a=document.createElement('a');a.href=url;a.download='manixam-game.pgn';a.click();setTimeout(()=>URL.revokeObjectURL(url),1000);$('tool-status').textContent='PGN download started.'});
$('fullscreen-btn').addEventListener('click',()=>{if(!document.fullscreenElement){document.documentElement.requestFullscreen?.().catch(()=>{})}else document.exitFullscreen?.()});
$('sound-toggle').addEventListener('click',()=>{window.__manixSoundOff=!window.__manixSoundOff;$('sound-toggle').textContent=window.__manixSoundOff?'🔇 Sound: Off':'🔊 Sound: On';if(!window.__manixSoundOff)playSound()});
$('coords-toggle').addEventListener('click',()=>{document.body.classList.toggle('hide-coords');$('coords-toggle').textContent=document.body.classList.contains('hide-coords')?'Coordinates: Off':'Coordinates: On'});
$('legal-toggle').addEventListener('click',()=>{document.body.classList.toggle('no-legal');$('legal-toggle').textContent=document.body.classList.contains('no-legal')?'Legal hints: Off':'Legal hints: On'});

document.addEventListener('keydown',e=>{if(e.target&&['INPUT','TEXTAREA','SELECT'].includes(e.target.tagName))return;if(e.key.toLowerCase()==='h')hintMove();if(e.key.toLowerCase()==='u')$('undo').click();if(e.key.toLowerCase()==='f')$('flip').click();if(e.key==='Escape')$('close-options').click()});
$('game-mode').addEventListener('change',()=>{if(started&&!ended){$('status').textContent='Mode changes apply when you start a new game.'}});
window.__imnSafeCopy=safeCopy;
window.__IMNOnline={
 start(color,moves,onMove,onResign,onDraw){window.__imnOnline=true;window.__imnGameType='online';window.__imnOnlineMoveCallback=onMove;window.__imnOnlineResignCallback=onResign;window.__imnOnlineDrawCallback=onDraw;$('color').value=color;$('game-mode').value='normal';newGame(true);this.applyRemote(moves||[]);},
 applyRemote(moves){stopBotWorker();botToken++;clearTimeout(botTimer);busy=false;const wasStarted=started;state=initial();history=[];sanHistory=[];lastMove=null;for(const u of (moves||[])){const m=legal(state).find(x=>moveText(x)===u);if(!m)break;sanHistory.push(sanFor(state,m));state=apply(state,m);history.push(u);lastMove=[m[0],m[1]];}ended=false;gameResult='*';if(wasStarted){render();runTimer();if(state.t===(player==='w'?1:-1)&&premove)executePremove();}},
 finish(result){if(!ended){window.__imnOnlineRemoteEnding=true;finishGame(result,'Online match finished.');window.__imnOnlineRemoteEnding=false;}},
 stop(){window.__imnOnline=false;window.__imnOnlineMoveCallback=null;window.__imnOnlineResignCallback=null;window.__imnOnlineDrawCallback=null;window.__imnOnlineFinishCallback=null;}
};
function fenForState(s){let rows=[];for(let r=0;r<8;r++){let row='',empty=0;for(let c=0;c<8;c++){let p=s.b[r*16+c];if(p==='.')empty++;else{if(empty)row+=empty;empty=0;row+=p}}if(empty)row+=empty;rows.push(row)}let castle='';if(s.c&1)castle+='K';if(s.c&2)castle+='Q';if(s.c&4)castle+='k';if(s.c&8)castle+='q';return rows.join('/')+' '+(s.t===1?'w':'b')+' '+(castle||'-')+' '+(s.ep>=0?sq(s.ep):'-')+' '+s.half+' '+s.full}
window.__IMNChessCore={initial,legal,sanFor,apply,sq,fen:fenForState};
setupSettings();render();updateClocks();
})();



(()=>{
 const firebaseConfig={
  apiKey:"AIzaSyCbQM7A5iDOu0B9rmGtbu5wbaL7ADF9Wg4",
  authDomain:"imnafees3-engine.firebaseapp.com",
  projectId:"imnafees3-engine",
  storageBucket:"imnafees3-engine.firebasestorage.app",
  messagingSenderId:"233337062105",
  appId:"1:233337062105:web:958b9abd196e3d6a3e34c8",
  measurementId:"G-DWQ3L5QGTR"
 };
 const el=id=>document.getElementById(id);
 const overlay=el('account-overlay'),msg=el('account-message');
 const say=t=>{msg.textContent=t};
 try{
  if(!firebase.apps.length) firebase.initializeApp(firebaseConfig);
  const auth=firebase.auth(),db=firebase.firestore();
  window.__nafeesLoadHistory=target=>{if(!auth.currentUser){target.textContent='Sign in to view your last 3 matches.';return}userRef(auth.currentUser.uid).collection('games').orderBy('createdAt','desc').limit(3).get().then(s=>{target.innerHTML='';if(s.empty){target.textContent='No completed matches yet.';return}s.forEach(d=>{const g=d.data(),row=document.createElement('div');row.className='social-item';const label=document.createElement('span');label.textContent=(g.opponent||'Chess match')+' · '+(g.result||'Finished')+' · '+(g.dateLabel||'');row.append(label);if(g.pgn){const b=document.createElement('button');b.className='secondary';b.textContent='Copy PGN';b.onclick=()=>window.__imnSafeCopy(g.pgn);row.append(b)}target.append(row)})}).catch(e=>target.textContent='History unavailable: '+e.message)};
  window.__nafeesProfile=target=>{const u=auth.currentUser;if(!u){target.textContent='Sign in to view your profile.';return}userRef(u.uid).get().then(s=>{const d=s.data()||{};target.textContent='@'+(d.username||u.displayName||'player')+' · '+u.email+' · Joined '+(d.createdAt?.toDate?.().toLocaleDateString?.()||'recently')+' · Games '+(d.stats?.totalGames||0)+' · Wins '+(d.stats?.wins||0)+' · Losses '+(d.stats?.losses||0)+' · Draws '+(d.stats?.draws||0)})};
  window.__nafeesNotifications=async target=>{if(!auth.currentUser){target.textContent='Sign in to view notifications.';return}target.innerHTML='';try{const uid=auth.currentUser.uid,requests=await db.collection('friendRequests').where('to','==',uid).where('status','==','pending').get(),invites=await db.collection('onlineMatches').where('black','==',uid).where('status','==','invited').get(),accepted=await db.collection('friendRequests').where('from','==',uid).where('status','==','accepted').get();for(const d of requests.docs){const row=document.createElement('div');row.className='social-item';row.textContent='Friend request from @'+(d.data().fromUsername||'player');target.append(row)}for(const d of invites.docs){const row=document.createElement('div');row.className='social-item';row.textContent=(d.data().whiteName||'A friend')+' challenged you';target.append(row)}for(const d of accepted.docs){const row=document.createElement('div');row.className='social-item';row.textContent='Your friend request was accepted.';target.append(row)}if(!target.children.length)target.textContent='No new notifications.'}catch(e){target.textContent='Notifications unavailable: '+e.message}};

  window.__nafeesAnalyze=async(raw,statusEl,resultEl)=>{
   statusEl.textContent='Reading PGN and preparing move-by-move review…';resultEl.innerHTML='';
   const core=window.__IMNChessCore;if(!core){statusEl.textContent='Chess rules module is unavailable.';return}
   const stripComments=raw.replace(/\[[^\]]*\]/g,' ').replace(/\{[^}]*\}/g,' ').replace(/\([^)]*\)/g,' ').replace(/;[^\n]*/g,' ');
   const tokens=stripComments.replace(/\$\d+/g,' ').split(/\s+/).filter(Boolean).map(t=>t.replace(/^\d+\.(?:\.\.)?/,'')).filter(t=>t&&!/^(1-0|0-1|1\/2-1\/2|\*)$/.test(t));
   let st=core.initial(),moves=[];
   const norm=x=>String(x||'').replace(/[!?+#]+$/g,'').replace(/0-0-0/g,'O-O-O').replace(/0-0/g,'O-O');
   for(const tok of tokens){const clean=norm(tok);if(!clean)continue;const legal=core.legal(st);const m=legal.find(x=>norm(core.sanFor(st,x))===clean);if(!m){if(/^[a-hKQRBNOP0-9x=+-]+$/.test(clean)){statusEl.textContent='PGN could not be fully read near “'+tok+'”. Check the notation and try again.';return}continue}const before=core.fen(st),san=core.sanFor(st,m),uci=core.sq(m[0])+core.sq(m[1])+(m[2]||'');st=core.apply(st,m);moves.push({number:moves.length+1,san,uci,color:st.t===-1?'White':'Black',before,after:core.fen(st),best:'—',loss:0,kind:'Good',preScore:0,postScore:0});if(moves.length>=120)break}
   if(!moves.length){statusEl.textContent='Could not read moves from this PGN. Check the notation.';return}
   let worker;try{worker=new Worker('./stockfish-19-lite-single.js')}catch(e){statusEl.textContent='Could not start Stockfish. Check the two existing engine files.';return}
   let index=0,phase='before',ready=false,lastScore=0,done=false;
   const clamp=n=>Math.max(-1000,Math.min(1000,n));
   const scoreFromInfo=line=>{let m=line.match(/score cp (-?\d+)/);if(m)return +m[1];m=line.match(/score mate (-?\d+)/);if(m)return (+m[1]>0?10000:-10000)};
   const startPosition=()=>{if(index>=moves.length){finish();return}lastScore=0;const fen=phase==='before'?moves[index].before:moves[index].after;worker.postMessage('position fen '+fen);worker.postMessage('go movetime 450')};
   const classify=loss=>loss<=10?'Best':loss<=25?'Excellent':loss<=50?'Good':loss<=100?'Inaccuracy':loss<=200?'Mistake':'Blunder';
   const accuracy=arr=>arr.length?Math.max(0,Math.min(100,arr.reduce((sum,m)=>sum+100*Math.exp(-Math.max(0,m.loss)/180),0)/arr.length)):0;
   const finish=()=>{
    if(done)return;done=true;worker.terminate();const white=moves.filter(m=>m.color==='White'),black=moves.filter(m=>m.color==='Black');
    const wa=accuracy(white),ba=accuracy(black),counts={Best:0,Excellent:0,Good:0,Inaccuracy:0,Mistake:0,Blunder:0};moves.forEach(m=>counts[m.kind]++);
    const vals=moves.map(m=>clamp(m.preScore)),pts=vals.map((v,i)=>(i/(Math.max(1,vals.length-1))*600)+','+(80-(v+1000)/2000*70)).join(' ');
    const safe=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
    const stat=(label,value)=>'<div class="review-stat"><span>'+label+'</span><strong>'+value+'</strong></div>';
    const groups=['Best','Excellent','Good','Inaccuracy','Mistake','Blunder'];
    resultEl.innerHTML='<section class="review-summary"><h3>Game Review Summary</h3><div class="review-accuracy">'+stat('White Accuracy',wa.toFixed(1)+'%')+stat('Black Accuracy',ba.toFixed(1)+'%')+'</div><div class="review-counts">'+groups.map(k=>stat(k,counts[k])).join('')+'</div><p class="muted">Accuracy is an approximate Stockfish-based score for this review, not an official Chess.com formula.</p></section><h3>Evaluation graph</h3><svg viewBox="0 0 600 100" role="img" aria-label="Evaluation graph" style="width:100%;background:#191f29;border-radius:8px"><line x1="0" y1="45" x2="600" y2="45" stroke="#64748b" stroke-dasharray="4 4"/><polyline points="'+pts+'" fill="none" stroke="#4b9b75" stroke-width="2.5"/></svg><h3>Move-by-move analysis</h3><div class="review-table"><div class="review-table-head"><span>#</span><span>Move</span><span>Played</span><span>Best move</span><span>Loss</span><span>Review</span></div>'+moves.map(m=>'<div class="review-move"><span>'+m.number+'</span><span>'+m.color+'</span><strong>'+safe(m.san)+'</strong><span>'+safe(m.best)+'</span><span>'+Math.round(m.loss)+' cp</span><b class="review-tag tag-'+m.kind.toLowerCase()+'">'+m.kind+'</b></div>').join('')+'</div><h3>Errors to review</h3><div class="review-errors">'+['Inaccuracy','Mistake','Blunder'].map(k=>'<div class="review-error-group"><b>'+k+'s ('+counts[k]+')</b>'+(moves.filter(m=>m.kind===k).map(m=>'<p>'+m.color+' · Move '+m.number+' · '+safe(m.san)+' (best: '+safe(m.best)+', '+Math.round(m.loss)+' cp loss)</p>').join('')||'<p class="muted">None</p>')+'</div>').join('')+'</div>';
    statusEl.textContent='Review complete · '+moves.length+' moves analysed';
   };
   worker.onmessage=e=>{const line=String(e.data||'');if(line.includes('uciok')&&!ready){ready=true;worker.postMessage('isready');return}if(line.includes('readyok')){startPosition();return}if(line.startsWith('info ')){const sc=scoreFromInfo(line);if(sc!==undefined)lastScore=sc;return}if(line.startsWith('bestmove ')){
     const best=String(line.split(/\s+/)[1]||'—');
     if(phase==='before'){moves[index].preScore=lastScore;moves[index].best=best;phase='after';startPosition()}
     else{moves[index].postScore=lastScore;moves[index].loss=Math.max(0,moves[index].preScore+moves[index].postScore);moves[index].kind=classify(moves[index].loss);index++;phase='before';statusEl.textContent='Analysing move '+index+' of '+moves.length+'…';startPosition()}
    }};
   worker.onerror=()=>{if(!done){done=true;worker.terminate();statusEl.textContent='Stockfish could not load. Verify the JS and WASM files are beside the HTML.'}};
   worker.postMessage('uci');
  };
  window.__loadNafeesSocial=()=>loadSocial();

  window.addEventListener('imn-game-finished',async ev=>{if(!auth.currentUser)return;try{const u=auth.currentUser,detail=ev.detail||{};const games=userRef(u.uid).collection('games');await games.add({result:detail.result||'Finished',opponent:detail.gameType==='bot-vs-bot'?'Computer vs Computer':'Chess player',gameType:detail.gameType||'player-vs-bot',pgn:detail.pgn||'',dateLabel:new Date().toLocaleDateString(),createdAt:firebase.firestore.FieldValue.serverTimestamp()});if(detail.gameType!=='bot-vs-bot'){const isWin=(detail.result==='1-0'&&detail.playerColor==='w')||(detail.result==='0-1'&&detail.playerColor==='b');const isLoss=(detail.result==='0-1'&&detail.playerColor==='w')||(detail.result==='1-0'&&detail.playerColor==='b');const statKey=isWin?'wins':isLoss?'losses':'draws';await userRef(u.uid).set({stats:{[statKey]:firebase.firestore.FieldValue.increment(1),totalGames:firebase.firestore.FieldValue.increment(1)}},{merge:true})}const all=await games.orderBy('createdAt','desc').get();const batch=db.batch();all.docs.slice(3).forEach(d=>batch.delete(d.ref));if(all.docs.length>3)await batch.commit()}catch(e){console.warn('Could not save game history',e)}});
  el('account-open').addEventListener('click',()=>{overlay.classList.add('show');say('');});
  el('account-close').addEventListener('click',()=>overlay.classList.remove('show'));
  overlay.addEventListener('click',e=>{if(e.target===overlay)overlay.classList.remove('show')});
  el('account-signup').addEventListener('click',async()=>{
   const name=el('account-name').value.trim(),email=el('account-email').value.trim(),password=el('account-password').value;
   if(!name){say('Please enter a player name.');return} if(!email||password.length<6){say('Enter a valid email and a password of at least 6 characters.');return}
   const uname=cleanName(name);if(!/^[a-z0-9_]{3,20}$/.test(uname)){say('Username must be 3–20 letters, numbers or underscores.');return}let cred=null;try{cred=await auth.createUserWithEmailAndPassword(email,password);await cred.user.updateProfile({displayName:uname});await db.runTransaction(async tx=>{const ix=db.collection('usernames').doc(uname),got=await tx.get(ix);if(got.exists)throw new Error('That username is already taken.');tx.set(ix,{uid:cred.user.uid,username:uname,displayName:uname})});await userRef(cred.user.uid).set({displayName:uname,email:email,username:uname,createdAt:firebase.firestore.FieldValue.serverTimestamp(),stats:{wins:0,losses:0,draws:0}},{merge:true});say('Account created! Your username is @'+uname+'.')}catch(e){if(cred&&cred.user){try{await cred.user.delete()}catch(_){}}say(e.message)}
  });
  el('account-login').addEventListener('click',async()=>{
   const email=el('account-email').value.trim(),password=el('account-password').value;
   try{const cred=await auth.signInWithEmailAndPassword(email,password);const ref=db.collection('users').doc(cred.user.uid);const snap=await ref.get();if(!snap.exists)await ref.set({displayName:cred.user.displayName||'Player',email:cred.user.email,createdAt:firebase.firestore.FieldValue.serverTimestamp(),stats:{wins:0,losses:0,draws:0}},{merge:true});say('Logged in successfully!');}catch(e){say(e.message)}
  });
  el('account-logout').addEventListener('click',async()=>{try{await auth.signOut();say('Logged out.')}catch(e){say(e.message)}});

  // Username-based friends, challenges and rolling three-game history.
  let currentUser=null, socialUnsubs=[];
  const socialMsg=t=>{const n=el('social-message');if(n)n.textContent=t};
  const cleanName=v=>String(v||'').trim().replace(/^@/,'').toLowerCase();
  const userRef=uid=>db.collection('users').doc(uid);
  async function lookupUsername(uname){
   const key=cleanName(uname);
   const direct=await db.collection('usernames').doc(key).get();
   if(direct.exists&&direct.data()?.uid)return direct;
   const indexed=await db.collection('usernames').where('username','==',key).limit(1).get();
   if(!indexed.empty)return indexed.docs[0];
   const legacy=await db.collection('users').where('username','==',key).limit(1).get();
   if(!legacy.empty){const profile=legacy.docs[0],data=profile.data()||{};return {exists:true,data:()=>({uid:profile.id,username:key,displayName:data.displayName||key})};}
   return {exists:false,data:()=>({})};
  }

  const stopSocial=()=>{socialUnsubs.forEach(fn=>{try{fn()}catch(e){}});socialUnsubs=[]};
  async function loadSocial(){
   stopSocial();
   if(!currentUser){el('social-user-state').textContent='Sign in to use Friends and Online Play.';el('friend-list').innerHTML='<div class="social-muted">Sign in first.</div>';el('friend-requests').innerHTML='';el('game-history').innerHTML='';return}
   el('social-user-state').textContent='Signed in as @'+(currentUser.displayName||'player');
   const uid=currentUser.uid;
   socialUnsubs.push(db.collection('users').doc(uid).collection('friends').onSnapshot(async snap=>{
    const box=el('friend-list');box.innerHTML='';
    if(snap.empty){box.innerHTML='<div class="social-muted">No friends yet.</div>';return}
    for(const d of snap.docs){const f=d.data(),row=document.createElement('div');row.className='social-item';const name=document.createElement('span');name.textContent='@'+(f.username||'player');try{const profile=await userRef(d.id).get(),pd=profile.data()||{},seen=pd.lastSeen?.toDate?.().getTime?.()||0;name.textContent+=' · '+(pd.online&&Date.now()-seen<90000?'Online':'Offline')}catch(_){}const actions=document.createElement('div');actions.className='social-actions';const btn=document.createElement('button');btn.className='secondary';btn.textContent='Challenge';btn.onclick=()=>{el('challenge-username').value=f.username||'';sendChallenge()};const remove=document.createElement('button');remove.className='secondary';remove.textContent='Remove';remove.onclick=async()=>{if(!confirm('Remove @'+(f.username||'player')+' from your friends?'))return;try{const batch=db.batch();batch.delete(userRef(uid).collection('friends').doc(d.id));batch.delete(userRef(d.id).collection('friends').doc(uid));await batch.commit();socialMsg('Friend removed.')}catch(e){socialMsg('Could not remove friend: '+e.message)}};actions.append(btn,remove);row.append(name,actions);box.append(row)}
   },e=>socialMsg('Friends load error: '+e.message)));
   socialUnsubs.push(db.collection('friendRequests').where('to','==',uid).onSnapshot(snap=>{
    const box=el('friend-requests');box.innerHTML='';const pending=snap.docs.filter(d=>(d.data().status||'')==='pending');
    if(!pending.length){box.innerHTML='<div class="social-muted">No pending requests.</div>';return}
    pending.forEach(d=>{const v=d.data(),row=document.createElement('div');row.className='social-item';const label=document.createElement('span');label.textContent='@'+v.fromUsername+' wants to be your friend';const actions=document.createElement('div');actions.className='social-actions';const btn=document.createElement('button');btn.className='primary';btn.textContent='Accept';btn.onclick=async()=>{try{await db.runTransaction(async tx=>{const req=await tx.get(d.ref);if(!req.exists||req.data().status!=='pending'||req.data().to!==uid)throw new Error('Request is no longer available.');const v=req.data();tx.set(userRef(v.from).collection('friends').doc(uid),{uid,username:cleanName(currentUser.displayName),requestId:d.id,createdAt:firebase.firestore.FieldValue.serverTimestamp()});tx.set(userRef(uid).collection('friends').doc(v.from),{uid:v.from,username:v.fromUsername||'player',requestId:d.id,createdAt:firebase.firestore.FieldValue.serverTimestamp()});tx.update(d.ref,{status:'accepted',respondedAt:firebase.firestore.FieldValue.serverTimestamp()})});socialMsg('Friend added!')}catch(e){socialMsg(e.message)}};const reject=document.createElement('button');reject.className='secondary';reject.textContent='Decline';reject.onclick=async()=>{try{await d.ref.update({status:'declined',respondedAt:firebase.firestore.FieldValue.serverTimestamp()});socialMsg('Request declined.')}catch(e){socialMsg(e.message)}};actions.append(btn,reject);row.append(label,actions);box.append(row)})
   },e=>socialMsg('Requests load error: '+e.message)));
   socialUnsubs.push(db.collection('onlineMatches').where('black','==',uid).onSnapshot(snap=>{const box=el('online-invites');box.innerHTML='';const pending=snap.docs.filter(d=>d.data().status==='invited');if(!pending.length){box.innerHTML='<div class="social-muted">No pending challenges.</div>';return}pending.forEach(d=>{const v=d.data(),row=document.createElement('div');row.className='social-item';const label=document.createElement('span');label.textContent=(v.whiteName||'Friend')+' challenged you';const actions=document.createElement('div');actions.className='social-actions';const accept=document.createElement('button');accept.className='primary';accept.textContent='Accept';accept.onclick=async()=>{try{await d.ref.update({status:'active',acceptedAt:firebase.firestore.FieldValue.serverTimestamp(),turnUid:d.data().white});openOnlineMatch(d.id);socialMsg('Challenge accepted. Opening board…')}catch(e){socialMsg(e.message)}};const decline=document.createElement('button');decline.className='secondary';decline.textContent='Decline';decline.onclick=async()=>{try{await d.ref.update({status:'declined',respondedAt:firebase.firestore.FieldValue.serverTimestamp()});socialMsg('Challenge declined.')}catch(e){socialMsg(e.message)}};actions.append(accept,decline);row.append(label,actions);box.append(row)})},e=>socialMsg('Challenge notifications error: '+e.message)));
   socialUnsubs.push(userRef(uid).collection('games').orderBy('createdAt','desc').limit(3).onSnapshot(snap=>{
    const box=el('game-history');box.innerHTML='';
    if(snap.empty){box.innerHTML='<div class="social-muted">No completed matches yet.</div>';return}
    snap.forEach(d=>{const g=d.data(),row=document.createElement('div');row.className='social-item';const a=document.createElement('span');a.textContent=(g.opponent||'Chess match')+' · '+(g.result||'Finished');const b=document.createElement('span');b.textContent=g.dateLabel||'';row.append(a,b);if(g.pgn){const cp=document.createElement('button');cp.className='secondary';cp.textContent='Copy PGN';cp.onclick=()=>window.__imnSafeCopy(g.pgn).then(()=>socialMsg('PGN copied.')).catch(()=>socialMsg('Copy failed.'));row.append(cp)}box.append(row)})
   },e=>socialMsg('History load error: '+e.message)));
  }
  async function previewFriend(){const uname=cleanName(el('friend-username').value);if(!uname)return;try{const idx=await lookupUsername(uname);if(!idx.exists){socialMsg('Username not found. Check spelling and try again. Make sure the other account has a username.');return}const d=idx.data()||{};socialMsg('Found: @'+(d.username||uname)+' · '+(d.displayName||'Chess player'));}catch(e){socialMsg('Username search error: '+e.message)}}
  async function addFriend(){
   if(!currentUser){socialMsg('Please sign in first.');return}
   const uname=cleanName(el('friend-username').value);if(!/^[a-z0-9_]{3,20}$/.test(uname)){socialMsg('Username must be 3–20 letters, numbers or underscores.');return}
   try{
    const idx=await lookupUsername(uname);if(!idx.exists){socialMsg('Username not found. Check the other account username.');return}
    const target=idx.data().uid;if(target===currentUser.uid){socialMsg('You cannot add yourself.');return}
    const existing=await userRef(currentUser.uid).collection('friends').doc(target).get();if(existing.exists){socialMsg('Already friends.');return}
    const outgoing=await db.collection('friendRequests').where('from','==',currentUser.uid).get();if(outgoing.docs.some(d=>d.data().to===target&&d.data().status==='pending')){socialMsg('Request already sent.');return}
    await db.collection('friendRequests').add({from:currentUser.uid,to:target,fromUsername:cleanName(currentUser.displayName),status:'pending',createdAt:firebase.firestore.FieldValue.serverTimestamp()});socialMsg('Friend request sent to @'+uname+'.')
   }catch(e){socialMsg('Could not send request: '+e.message)}
  }
  async function sendChallenge(){
   if(!currentUser){socialMsg('Please sign in first.');return}
   const uname=cleanName(el('challenge-username').value);try{
    const idx=await lookupUsername(uname);if(!idx.exists){socialMsg('Username not found. Check the other account username.');return}
    const target=idx.data().uid;if(target===currentUser.uid){socialMsg('Choose another player.');return}
    const targetData=idx.data()||{};const roomRef=db.collection('onlineMatches').doc();await roomRef.set({white:currentUser.uid,black:target,whiteName:currentUser.displayName||'Player',blackName:targetData.displayName||uname,whiteUsername:cleanName(currentUser.displayName),blackUsername:uname,status:'invited',moves:[],result:'*',turnUid:currentUser.uid,timeControl:$('mode').value,customMinutes:+$('mins').value||10,incrementSeconds:+$('inc').value||0,createdAt:firebase.firestore.FieldValue.serverTimestamp()});const invite=location.origin+location.pathname+'?match='+roomRef.id;openOnlineMatch(roomRef.id);socialMsg('Challenge sent to @'+uname+'.');try{await safeCopy(invite)}catch(_){}
   }catch(e){socialMsg('Challenge failed: '+e.message)}
  }

   async function createOnlineRoom(){
    if(!currentUser){el('room-status').textContent='Please sign in first.';return}
    const chosen=el('room-color').value,hostColor=chosen==='random'?(Math.random()<.5?'w':'b'):chosen;
    const [minutes,inc]=el('room-time').value.split(',').map(Number);
    el('room-create').disabled=true;el('room-status').textContent='Creating your room…';
    try{
     let pin='',ref=null,created=false,lastCreateError=null;
     // Create directly instead of reading a non-existent document first.
     // This is compatible with Firestore Rules that allow create but restrict get.
     for(let attempt=0;attempt<8&&!created;attempt++){
      pin=String(100000+Math.floor(Math.random()*900000));ref=db.collection('onlineMatches').doc('room_'+pin);
      const white=hostColor==='w'?currentUser.uid:null,black=hostColor==='b'?currentUser.uid:null;
      try{
       await ref.set({roomPin:pin,roomType:'private',hostUid:currentUser.uid,hostColor,white,black,whiteName:hostColor==='w'?(currentUser.displayName||'Player'):'',blackName:hostColor==='b'?(currentUser.displayName||'Player'):'',whiteUsername:hostColor==='w'?cleanName(currentUser.displayName):'',blackUsername:hostColor==='b'?cleanName(currentUser.displayName):'',status:'room_waiting',moves:[],result:'*',turnUid:null,timeControl:minutes+','+inc,customMinutes:minutes,incrementSeconds:inc,createdAt:firebase.firestore.FieldValue.serverTimestamp()});
       created=true;
      }catch(err){lastCreateError=err;if(err.code==='permission-denied')throw err;}
     }
     if(!created)throw lastCreateError||new Error('Could not create a unique room PIN. Please try again.');
     el('room-created').classList.remove('hidden');el('room-pin-display').textContent=pin;
     el('room-status').textContent='Waiting for another player. Share this PIN; the match starts when they join.';
     openOnlineMatch(ref.id);
    }catch(e){el('room-status').textContent='Room creation failed: '+e.message}
    finally{el('room-create').disabled=false}
   }
   async function joinOnlineRoom(){
    if(!currentUser){el('room-status').textContent='Please sign in first.';return}
    const pin=String(el('room-pin-input').value||'').replace(/\D/g,'');
    if(!/^\d{6}$/.test(pin)){el('room-status').textContent='Enter the 6-digit room PIN.';return}
    const ref=db.collection('onlineMatches').doc('room_'+pin);
    el('room-join').disabled=true;el('room-status').textContent='Joining room…';
    try{
     await db.runTransaction(async tx=>{
      const snap=await tx.get(ref);
      if(!snap.exists)throw new Error('Room PIN not found. Check the PIN and try again.');
      const d=snap.data()||{};
      // A transaction can retry after another attempt has already joined.
      // If this account is already one of the two players, treat it as success.
      if(d.status==='active' && (d.white===currentUser.uid || d.black===currentUser.uid)) return;
      if(d.status!=='room_waiting')throw new Error('Room status is "'+String(d.status||'missing')+'". Ask the host to create a fresh room PIN.');
      if(d.hostUid===currentUser.uid)throw new Error('You cannot join your own room with the same account.');
      if(d.white && d.black)throw new Error('This room is already full. Ask the host to create a new room.');
      const color=d.hostColor==='w'?'b':'w',updates={status:'active',turnUid:d.hostColor==='w'?d.hostUid:currentUser.uid,joinedAt:firebase.firestore.FieldValue.serverTimestamp()};
      if(color==='w'){updates.white=currentUser.uid;updates.whiteName=currentUser.displayName||'Player';updates.whiteUsername=cleanName(currentUser.displayName)}
      else{updates.black=currentUser.uid;updates.blackName=currentUser.displayName||'Player';updates.blackUsername=cleanName(currentUser.displayName)}
      tx.update(ref,updates);
     });
     el('room-status').textContent='Joined! Opening the chess match…';el('social-overlay').classList.remove('show');openOnlineMatch(ref.id);
    }catch(e){el('room-status').textContent='Could not join: '+e.message}
    finally{el('room-join').disabled=false}
   }
   el('room-create').addEventListener('click',createOnlineRoom);
   el('room-join').addEventListener('click',joinOnlineRoom);
   el('room-pin-input').addEventListener('input',e=>{e.target.value=e.target.value.replace(/\D/g,'').slice(0,6)});
   el('room-pin-input').addEventListener('keydown',e=>{if(e.key==='Enter')joinOnlineRoom()});
   el('room-copy').addEventListener('click',async()=>{const pin=el('room-pin-display').textContent;try{await safeCopy(pin);el('room-status').textContent='Room PIN copied.'}catch(_){el('room-status').textContent='Copy failed. Select the PIN manually.'}});

  window.__nafeesRematch=async()=>{const uname=window.__nafeesOnlineRematchUsername;if(!uname){el('social-overlay').classList.add('show');socialMsg('Could not identify your opponent. Enter their username to challenge again.');return}el('challenge-username').value=uname;el('social-overlay').classList.add('show');await sendChallenge()};
  el('social-open').addEventListener('click',()=>{el('social-overlay').classList.add('show');loadSocial()});
  el('social-close').addEventListener('click',()=>el('social-overlay').classList.remove('show'));
  el('social-overlay').addEventListener('click',e=>{if(e.target===el('social-overlay'))el('social-overlay').classList.remove('show')});
  el('friend-add').addEventListener('click',addFriend);el('friend-username').addEventListener('change',previewFriend);el('friend-username').addEventListener('keydown',e=>{if(e.key==='Enter')previewFriend()});
  el('challenge-send').addEventListener('click',sendChallenge);


  let activeOnlineUnsub=null,activeOnlineId=null,onlineBoardId=null,onlineLocalPly=-1;
  function openOnlineMatch(id){if(activeOnlineUnsub)activeOnlineUnsub();activeOnlineId=id;activeOnlineUnsub=db.collection('onlineMatches').doc(id).onSnapshot(snap=>{if(!snap.exists)return;const m=snap.data();if(m.drawOfferBy&&m.drawOfferBy!==currentUser.uid&&m.drawOfferHandledBy!==currentUser.uid){const accept=confirm('Your opponent offers a draw. Accept?');if(accept)db.collection('onlineMatches').doc(id).update({status:'completed',result:'1/2-1/2',drawOfferHandledBy:currentUser.uid,endedAt:firebase.firestore.FieldValue.serverTimestamp()});else db.collection('onlineMatches').doc(id).update({drawOfferHandledBy:currentUser.uid,drawOfferBy:null});}if(m.status==='room_waiting'){el('room-status').textContent='Room '+(m.roomPin||'')+' is waiting for an opponent.';return}if(m.status==='invited'){socialMsg('Waiting for your friend to accept the challenge…');return}if(m.status==='declined'){socialMsg('Challenge was declined.');return}if(m.status==='active'||m.status==='completed'){const color=m.white===currentUser.uid?'w':'b';$('mode').value=m.timeControl||'10,0';if(m.customMinutes)$('mins').value=m.customMinutes;if(m.incrementSeconds!==undefined)$('inc').value=m.incrementSeconds;window.__nafeesOnlineRematchUsername=m.white===currentUser.uid?(m.blackUsername||''):(m.whiteUsername||'');if(!window.__imnOnline||onlineBoardId!==id){onlineBoardId=id;onlineLocalPly=(m.moves||[]).length;window.__imnOnlineFinishCallback=async result=>{try{await db.collection('onlineMatches').doc(id).update({status:'completed',result,endedAt:firebase.firestore.FieldValue.serverTimestamp()})}catch(e){console.warn('Could not sync final result',e)}};window.__IMNOnline.start(color,m.moves||[],async uci=>{try{const ref=db.collection('onlineMatches').doc(id);await db.runTransaction(async tx=>{const snap=await tx.get(ref);if(!snap.exists)throw new Error('Match not found');const d=snap.data();if(d.status!=='active'||d.turnUid!==currentUser.uid)throw new Error('Not your turn');const next=d.white===currentUser.uid?d.black:d.white;tx.update(ref,{moves:[...(d.moves||[]),uci],turnUid:next,updatedAt:firebase.firestore.FieldValue.serverTimestamp()})})}catch(e){socialMsg('Move sync failed: '+e.message)}},async()=>{const ref=db.collection('onlineMatches').doc(id),result=m.white===currentUser.uid?'0-1':'1-0';await ref.update({status:'completed',result,endedAt:firebase.firestore.FieldValue.serverTimestamp()})},async()=>{await db.collection('onlineMatches').doc(id).update({drawOfferBy:currentUser.uid,drawOfferHandledBy:null,drawOfferAt:firebase.firestore.FieldValue.serverTimestamp()});socialMsg('Draw offer sent.')})}else if((m.moves||[]).length!==onlineLocalPly){onlineLocalPly=(m.moves||[]).length;window.__IMNOnline.applyRemote(m.moves||[])}if(m.status==='completed'){window.__IMNOnline.finish(m.result);socialMsg('Online match finished: '+m.result)}}},e=>socialMsg('Online match connection failed: '+e.message));}
  let presenceTimer=null,presenceUid=null;window.addEventListener('pagehide',()=>{if(presenceUid)userRef(presenceUid).set({online:false,lastSeen:firebase.firestore.FieldValue.serverTimestamp()},{merge:true}).catch(()=>{})});auth.onAuthStateChanged(async user=>{if(presenceTimer){clearInterval(presenceTimer);presenceTimer=null}if(presenceUid&&presenceUid!==user?.uid)userRef(presenceUid).set({online:false,lastSeen:firebase.firestore.FieldValue.serverTimestamp()},{merge:true}).catch(()=>{});currentUser=user;presenceUid=user?.uid||null;if(user){const touchPresence=()=>userRef(user.uid).set({online:true,lastSeen:firebase.firestore.FieldValue.serverTimestamp()},{merge:true}).catch(()=>{});touchPresence();presenceTimer=setInterval(touchPresence,45000);try{const profile=await userRef(user.uid).get(),pd=profile.data()||{};let uname=cleanName(pd.username||user.displayName);if(/^[a-z0-9_]{3,20}$/.test(uname)){let ix=db.collection('usernames').doc(uname),existing=await ix.get();if(existing.exists&&existing.data()?.uid!==user.uid){const base=uname.slice(0,15);uname=(base+user.uid.slice(-4)).slice(0,20);await user.updateProfile({displayName:uname});ix=db.collection('usernames').doc(uname);existing=await ix.get();}if(!existing.exists)await ix.set({uid:user.uid,username:uname,displayName:uname});await userRef(user.uid).set({username:uname,displayName:uname,email:user.email||pd.email||''},{merge:true});}}catch(e){console.warn('Username index repair failed',e)}}loadSocial();if(window.__nafeesLoadHistory)window.__nafeesLoadHistory(document.getElementById('home-history-preview'));if(window.__nafeesProfile)window.__nafeesProfile(document.getElementById('profile-content'));const matchParam=new URLSearchParams(location.search).get('match');if(user&&matchParam)openOnlineMatch(matchParam);el('account-state').textContent=user?`Signed in as @${cleanName(user.displayName)||user.email}`:'Sign in or create your IMNafees3 Chess account.';el('account-signup').style.display=user?'none':'inline-block';el('account-login').style.display=user?'none':'inline-block';el('account-logout').style.display=user?'inline-block':'none';});
 }catch(e){el('account-open').addEventListener('click',()=>{overlay.classList.add('show');say('Firebase could not start. Check your internet connection and Firebase project settings.');});}
})();



(()=>{
 const $=id=>document.getElementById(id);let activePage='home',allowExit=false;
 function renderPage(name){
  activePage=name;
  document.querySelectorAll('.page').forEach(p=>p.classList.toggle('hidden',p.id!=='page-'+name));
  document.querySelectorAll('.nav-item').forEach(b=>b.classList.toggle('active',b.dataset.page===name));
  if(name==='play')$('page-play').classList.remove('hidden');
  if(name==='friends'){$('social-overlay').classList.add('show');window.__loadNafeesSocial?.()}
  if(name==='history')refreshHistoryPage();if(name==='profile')refreshProfile();if(name==='notifications')refreshNotifications();
 }
 function goPage(name,fromPop=false){
  if(document.body.classList.contains('playing')&&name!=='play'){
   if(!fromPop&&!confirm('Leave the current match screen?'))return;
   document.body.classList.remove('playing','options-open');$('match-dock').classList.add('hidden');
  }
  if(!fromPop)history.pushState({imnPage:name},'','#'+name);
  renderPage(name);
 }
 document.querySelectorAll('.nav-item').forEach(b=>b.addEventListener('click',()=>goPage(b.dataset.page)));
 $('home-play').onclick=()=>goPage('play');$('home-online').onclick=()=>goPage('friends');$('home-computer').onclick=()=>{goPage('play');$('game-mode').value='normal';$('botbot-settings').classList.add('hidden');$('botbot-settings').setAttribute('aria-hidden','true')};$('home-friends').onclick=()=>goPage('friends');$('home-history').onclick=()=>goPage('history');$('profile-settings').onclick=()=>goPage('settings');$('profile-notifications').onclick=()=>goPage('notifications');$('open-friends-page').onclick=()=>goPage('friends');
 $('social-open').onclick=()=>{$('social-overlay').classList.add('show');window.__loadNafeesSocial?.()};
 function refreshHistoryPage(){const target=$('history-page-list');if(!window.__nafeesLoadHistory){target.textContent='Sign in to view your last 3 matches.';return}window.__nafeesLoadHistory(target)}
 function refreshProfile(){const target=$('profile-content');if(!window.__nafeesProfile){target.textContent='Sign in to view your profile.';return}window.__nafeesProfile(target)}
 function refreshNotifications(){const target=$('notifications-list');if(!window.__nafeesNotifications){target.textContent='Sign in to view notifications.';return}window.__nafeesNotifications(target)}
 const ac=window.__IMNChessCore;let aState=ac?ac.initial():null,aStates=[],aMoves=[],aIndex=0,aSelected=-1,aTargets=[];
 const aGlyph={K:'♔',Q:'♕',R:'♖',B:'♗',N:'♘',P:'♙',k:'♚',q:'♛',r:'♜',b:'♝',n:'♞',p:'♟'};
 function aRender(){if(!ac||!aState)return;const board=$('analysis-board');board.innerHTML='';for(let i=0;i<128;i++){if(i&0x88){i+=7;continue}const sq=document.createElement('button');sq.type='button';sq.className='analysis-square '+((((i>>4)+(i&7))%2)?'dark':'light');if(i===aSelected)sq.classList.add('selected');if(aTargets.includes(i))sq.classList.add('target');const piece=aState.b[i];if(piece!=='.'){const span=document.createElement('span');span.textContent=aGlyph[piece];span.className='analysis-piece '+(piece===piece.toUpperCase()?'white-piece':'black-piece');sq.append(span)}sq.dataset.square=String(i);sq.onclick=()=>aClick(i);board.append(sq)}
  const list=$('analysis-moves');list.innerHTML='';if(!aMoves.length)list.textContent='No moves yet. Select a piece and destination to analyse a line.';else aMoves.forEach((m,i)=>{const b=document.createElement('button');b.type='button';b.className='analysis-move'+(i===aIndex-1?' active':'');b.textContent=(Math.floor(i/2)+1)+(i%2?'. ':'... ')+m.san;b.onclick=()=>aGo(i+1);list.append(b)});
  $('analysis-status').textContent='Position '+aIndex+' / '+aMoves.length+' half-moves';}
 function aLoadMoves(uciList){aState=ac.initial();aStates=[aState];aMoves=[];for(const uci of uciList){const m=ac.legal(aState).find(m=>ac.sq(m[0])+ac.sq(m[1])+(m[2]||'')===uci);if(!m)break;const san=ac.sanFor(aState,m);aState=ac.apply(aState,m);aMoves.push({uci,san});aStates.push(aState)}aIndex=aMoves.length;aSelected=-1;aTargets=[];aRender();aUpdatePGN()}
 function aGo(n){aIndex=Math.max(0,Math.min(aMoves.length,n));aState=aStates[aIndex];aSelected=-1;aTargets=[];aRender()}
 function aClick(i){if(!aState)return;if(aSelected>=0&&aTargets.includes(i)){const candidates=ac.legal(aState).filter(m=>m[0]===aSelected&&m[1]===i);let m=candidates.find(m=>m[2]==='q')||candidates.find(m=>!m[2])||candidates[0];if(m){aMoves=aMoves.slice(0,aIndex);aStates=aStates.slice(0,aIndex+1);const san=ac.sanFor(aState,m),uci=ac.sq(m[0])+ac.sq(m[1])+(m[2]||'');aState=ac.apply(aState,m);aMoves.push({uci,san});aStates.push(aState);aIndex++;aSelected=-1;aTargets=[];aRender();aUpdatePGN()}return}if(aState.b[i]!=='.'&&(aState.b[i]===aState.b[i].toUpperCase()?1:-1)===aState.t){aSelected=i;aTargets=ac.legal(aState).filter(m=>m[0]===i).map(m=>m[1])}else{aSelected=-1;aTargets=[]}aRender()}
 function aUpdatePGN(){const rows=[];for(let i=0;i<aMoves.length;i+=2)rows.push((Math.floor(i/2)+1)+'. '+aMoves[i].san+(aMoves[i+1]?' '+aMoves[i+1].san:''));$('analysis-pgn').value=rows.join(' ')+' '+(aMoves.length?'*':'')}
 function aParsePGN(raw){const clean=raw.replace(/\[[^\]]*\]/g,' ').replace(/\{[^}]*\}/g,' ').replace(/\([^)]*\)/g,' ').replace(/;[^\n]*/g,' ').replace(/\$\d+/g,' ');const tokens=clean.split(/\s+/).map(t=>t.replace(/^\d+\.(?:\.\.)?/,'' )).filter(t=>t&&!/^(1-0|0-1|1\/2-1\/2|\*)$/.test(t));let s=ac.initial(),out=[];for(const token of tokens){const norm=x=>String(x||'').replace(/[!?+#]+$/g,'').replace(/0-0-0/g,'O-O-O').replace(/0-0/g,'O-O');const m=ac.legal(s).find(m=>norm(ac.sanFor(s,m))===norm(token));if(!m)continue;out.push(ac.sq(m[0])+ac.sq(m[1])+(m[2]||''));s=ac.apply(s,m)}return out}
 $('analysis-new').onclick=()=>{aLoadMoves([]);$('analysis-engine-lines').textContent='New analysis position. Play moves for either side.';$('analysis-results').innerHTML=''};
 $('analysis-load').onclick=()=>{try{const raw=$('analysis-pgn').value.trim();if(!raw)throw Error('Paste or upload a PGN first.');const moves=aParsePGN(raw);if(!moves.length)throw Error('No readable moves found in this PGN.');aLoadMoves(moves);$('analysis-status').textContent='PGN loaded · '+moves.length+' half-moves.';$('analysis-results').innerHTML=''}catch(e){$('analysis-status').textContent=e.message}};
 $('analysis-prev').onclick=()=>aGo(aIndex-1);$('analysis-next').onclick=()=>aGo(aIndex+1);
 $('analysis-copy').onclick=async()=>{aUpdatePGN();try{await navigator.clipboard.writeText($('analysis-pgn').value);$('analysis-status').textContent='PGN copied.'}catch(e){$('analysis-pgn').select();$('analysis-status').textContent='Select and copy the PGN.'}};
 $('analysis-engine').onclick=()=>{if(!aState){$('analysis-engine-lines').textContent='Analysis board is unavailable.';return}const out=$('analysis-engine-lines');out.textContent='Stockfish is analysing this position…';let w;try{w=new Worker('./stockfish-19-lite-single.js')}catch(e){out.textContent='Could not start Stockfish. Check engine files.';return}let ready=false,lastInfo='';w.onmessage=e=>{const line=String(e.data||'');if(line.includes('uciok')&&!ready){ready=true;w.postMessage('isready')}else if(line.includes('readyok')){w.postMessage('position fen '+ac.fen(aState));w.postMessage('go depth 14')}else if(line.startsWith('info ')&&line.includes(' pv ')){const pv=line.match(/ pv (.+)$/);if(pv)lastInfo=pv[1]}else if(line.startsWith('bestmove ')){const best=line.split(/\s+/)[1];const toSan=(uci,position)=>{const m=ac.legal(position).find(x=>ac.sq(x[0])+ac.sq(x[1])+(x[2]||'')===uci);return m?{san:ac.sanFor(position,m),state:ac.apply(position,m)}:null};const first=toSan(best,aState);let pvSan=[],pvState=aState;for(const u of (lastInfo||best).split(/\s+/)){const step=toSan(u,pvState);if(!step)break;pvSan.push(step.san);pvState=step.state}out.textContent='Best move: '+(first?first.san:best)+' ('+best+')\nEngine line: '+(pvSan.join(' ')||best);w.terminate()}};w.onerror=()=>{out.textContent='Stockfish could not load. Check the JS and WASM files.';w.terminate()};w.postMessage('uci')};
 $('analysis-file-button').onclick=()=>$('analysis-file').click();$('analysis-file').onchange=async e=>{const f=e.target.files?.[0];if(f){$('analysis-pgn').value=await f.text();$('analysis-load').click()}};
 $('analysis-run').onclick=()=>{const raw=$('analysis-pgn').value.trim();if(!raw){$('analysis-status').textContent='Paste or upload one PGN first.';return}if(!window.__nafeesAnalyze){$('analysis-status').textContent='Analysis engine is not ready.';return}window.__nafeesAnalyze(raw,$('analysis-status'),$('analysis-results'))};
 if(ac){aLoadMoves([])}
 if(!history.state?.imnPage)history.replaceState({imnPage:'home',imnRoot:true},'','#home');
 window.addEventListener('popstate',e=>{
  if(allowExit)return;
  if(document.body.classList.contains('options-open')){document.body.classList.remove('options-open');return}
  if(e.state?.imnMatch&&document.body.classList.contains('playing'))return;
  if($('social-overlay').classList.contains('show')){$('social-overlay').classList.remove('show');return}
  if($('account-overlay').classList.contains('show')){$('account-overlay').classList.remove('show');return}
  if(document.body.classList.contains('playing')){
   if(confirm('Leave the current match? Your match will not be deleted.')){
    document.body.classList.remove('playing');$('match-dock').classList.add('hidden');renderPage(e.state?.imnPage||'home');
   }else history.pushState({imnPage:'play',imnMatch:true},'','#match');
   return;
  }
  if(!e.state?.imnPage){
   if(confirm('Exit Nafees Chess World?')){allowExit=true;return}
   history.pushState({imnPage:'home',imnRoot:true},'','#home');renderPage('home');return;
  }
  renderPage(e.state.imnPage);
 });
 window.__nafeesGoPage=goPage;
 renderPage(location.hash.slice(1)&&document.getElementById('page-'+location.hash.slice(1))?location.hash.slice(1):'home');
})();

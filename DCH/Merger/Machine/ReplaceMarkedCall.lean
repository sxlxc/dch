module

public import DCH.Merger.Machine.ReplaceRecoverQueue

/-! One call from marked equality changes and old ray fingers through
the public return. A single amortized inequality includes the actual
finger walks, the bridge searches, the releases and publication. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s u : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room}
local notation "ctx_" => ent.scheduledContext old lost
local notation "events_" => EventArchive was I root dir (fun g => cells g A B) (locate es) prior addr old (footprint root l r A B es)

structure BridgeImage (was : Storage) (I : Inputs) (root l r : ℕ) (A B : List Cell) (es : List Item)
    (prior : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (old : Ray→Option RayRow)
    (atlas : Atlas I (fun g => cells g A B)) : Prop where
  ready : ∃regs,SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es
  arcs : atlas.Stored was (locate es) prior
  private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es
  unique : ∀q∈(A++B).map Cell.point,∀x∈(A++B).map Cell.point,∀f g,prior q f=prior x g → q=x ∧ f=g
  events : EventArchive was I root dir (fun g => cells g A B) (locate es) prior addr old (footprint root l r A B es)
  incoming : Incoming was I (locate es)
  hidden : HiddenClear was I (locate es)
  shown : Doubly was (I.visible.map (locate es))

def repairPotential (I : Inputs) (sel : Finset Point) (csp : ℕ) :=
  bridgePotential I sel csp*potentialScale+rayPotential I

def repairConstant (csp : ℕ) := queueConstant csp+(fingerCharge 0+4*(RayScan.unit false+RayScan.unit true))+1

def appendRepairs (d : Bool) (P : Routine Width F) :=
  appendQueue d (.seq 5 P ((recoverFingers d).bank (R+R)))

private theorem combined_cost (base n m first fingers x y a b c q : ℕ)
    (prefix_ : first+b≤a+fingers*(1+n))
    (suffix : x+y≤base+1+first+c+q*(1+n+m)) :
    x+(y+b)≤base+(c+a)+(q+fingers+1)*(1+n+m) := by
  have more := Nat.mul_le_mul_left fingers (Nat.le_add_right (1+n) m)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

variable {atlas : Atlas I (fun g => cells g A B)}

structure BridgeEntry.MarkedDelta.Returned (input : ent.MarkedDelta s dir addr old lost born)
    (h : Storage) : Prop where
  entry : EntryImage h (J) post.loc post.chain
  hidden : HiddenClear h (J) post.loc
  indexed : ∃regs : Fin 10→Word,Indexed ⟨regs,h⟩ (J) root l r (post.chain false) (post.chain true) post.loc
  retained : h.keys.card+(I.eventSet \ (J).eventSet).card+5+(bankIds post.bank).length≤s.size+4
  events : ∃dest qs now,NextEvents I (J) addr qs now dest ∧ EndpointIndex.Image h (J) room dest (J).eventSet
  trace : ∃u : Mem,u.heap.keys=s.heap.keys ∧ (∀j f,j≠dir ∨ (∀i,f≠rayField i) → read u.heap j f=read s.heap j f) ∧
    ∃arg : ent.DispatchInput u dir addr old lost born,arg.Returned h

theorem BridgeEntry.MarkedDelta.evaluation (input : ent.MarkedDelta s dir addr old lost born)
    (rep : BridgeImage was I root l r A B es prior dir addr old atlas)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (fingers : ∀i,read s.heap dir (rayField i)=read v.heap dir (rayField i))
    (sel next : Finset Point) (keep : PreservesSelections I (J) sel next) (csp : ℕ)
    (inner : Reg→Word) (outer : Fin (R+R)→Word) (P : Routine Width F) (start : WorkingStore) {work peak}
    (prefix_ : P.Runs start ((s.extend inner).extend outer) work peak) :
    let Q := appendRepairs d P
    ∃res : CallResult (wideInterface Q).machine.State,
      (wideInterface Q).evaluates (Q.state Q.first start) res ∧ res.output=(I.report (J)).map post.loc ∧
      input.Returned res.state.heap ∧ (∀q∈I.visible,q∈(J).visible → post.loc q=locate es q) ∧
      res.time+repairPotential (J) next csp≤work+repairPotential I sel csp+repairConstant csp*(1+L.length+res.output.length) ∧
      res.peak≤max peak (s.size+4+res.output.length) := by
  obtain ⟨regs,table⟩ := rep.ready
  have layout := ent.retirement_facts table legal gone atlas rep.arcs rep.private_ rep.unique
  obtain ⟨u,tmp,k,step,bill,keys,reads,arg⟩ := input.recover table legal gp gp' ex ex' atlas rep.arcs rep.private_ layout rep.events packet fingers inner
  have begin_ := Routine.seq_runs (5 : Fin Width) prefix_ ((recoverFingers d).bank_runs outer step)
  have shown : Doubly was (I.visible.map post.loc) := by
    rw [List.map_congr_left (g:=locate es) (fun x m => post.stable x m)]
    exact rep.shown
  obtain ⟨res,call,out,ret,stable,cost,pk⟩ := arg.evaluation table legal gone gp gp' ex ex' rep.incoming rep.hidden
    atlas rep.arcs rep.private_ rep.unique shown sel next keep csp tmp outer _ start begin_
  have size : u.size=s.size := congrArg Finset.card keys
  have charge := bill.trans (Nat.add_le_add_left (fingerCharge_linear L.length) _)
  refine ⟨res,call,out,⟨ret.entry,ret.hidden,ret.indexed,size ▸ ret.retained,?_,u,keys,reads,arg,ret⟩,stable,?_,?_⟩
  · obtain ⟨w,y,z,qs,now,dest,ran,done_,idx,r⟩ := ret.trace
    exact ⟨dest,qs,now,idx.next,r.index⟩
  · exact combined_cost work L.length res.output.length k _ res.time (bridgePotential (J) next csp*potentialScale)
      (rayPotential I) (rayPotential (J)) (bridgePotential I sel csp*potentialScale) (queueConstant csp) charge cost
  · rw [size] at pk
    exact pk.trans (by omega)

end DCH.Merger.Physical.PaperReplace

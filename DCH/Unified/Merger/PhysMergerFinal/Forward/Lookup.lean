module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Fingers
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Cost
public import DCH.Unified.Merger.ColumnRay.QueryInput
import Mathlib.Tactic

/-! Recover both sides of the bracket from the predecessor leaf and its
successor. Registers 16 and 17 retain their addresses for the child probes. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp ColumnRay
open scoped Classical

open Exact (Labels leaf TaggedLocator)

variable {s : StoreCol} {o f : Rows} {phi root : ℕ} {xs : List Item}
  {v : ColumnRay.Window} {d : Span} {q : Exact.Query} {τ : Params}

def fetch : Step R_tp 10 := .seqList [
  .copy (Exact.cell rItem) (high 16),.read (high 16) nextField (high 17),
  .read (high 16) payloadField (port 1),.read (port 1) 2 (high 13),
  .read (high 17) payloadField (port 2),.read (port 2) 2 (high 12)]

structure Found (s t : StoreCol) (xs : List Item) (v : ColumnRay.Window) : Prop where
  heap : t.heap = s.heap
  bank : ∀ i, i ≠ 12 → i ≠ 13 → i ≠ 16 → i ≠ 17 → i ≠ 27 → bankRegs t i = bankRegs s i
  pred : bankRegs t 16 = leaf xs (v.left.length - 1)
  succ : bankRegs t 17 = leaf xs v.left.length
  west : bankRegs t 13 = .ptr v.l.cache
  east : bankRegs t 12 = .ptr v.r.cache

private theorem unpack (lab : Labels xs v.all) :
    ∃ b : ColumnRay.Block, xs = b.all ∧ Labels b.left v.left ∧ Labels b.right v.right ∧
      b.a.payload = .ptr v.l.addr ∧ b.b.payload = .ptr v.r.addr := by
  simp only [Labels,Window.all,Window.left,Window.right,List.map_append,
    List.map_cons,List.append_assoc,List.singleton_append] at lab
  obtain ⟨pre,t,rfl,hp,hq⟩ := List.map_eq_append_iff.mp lab
  obtain ⟨i,t,rfl,hi,hq⟩ := List.map_eq_cons_iff.mp hq
  obtain ⟨j,suf,rfl,hj,hs⟩ := List.map_eq_cons_iff.mp hq
  exact ⟨⟨pre,i,j,suf⟩,by simp [Block.all,Block.left,Block.right],
    by simp [Labels,Block.left,Window.left,hp,hi],by simp [Labels,Block.right,Window.right,hj,hs],hi,hj⟩

private theorem fetch_runs {b : ColumnRay.Block} (model : Tree24Model root b.all phi o)
    (heap : s.heap = o ∪ f) (sep : o.Disjoint f)
    (lp : b.a.payload = .ptr v.l.addr) (rp : b.b.payload = .ptr v.r.addr)
    (loc : ∀ a ∈ v.all, TaggedLocator f a)
    (hl : b.left.length = v.left.length)
    (ptr : s.reg (Exact.cell rItem) = endWord true b.left) :
    ∃ t, (fetch.toRoutine (port 27)).Runs s t 11 s.size ∧ Found s t b.all v := by
  obtain ⟨a,c,ra,rc,next,_,payL,payR⟩ := links (s:=low s) model heap
  obtain ⟨⟨_,rl,hlc⟩,_⟩ := loc v.l (by simp [Window.all,Window.left])
  obtain ⟨⟨_,rr,hrc⟩,_⟩ := loc v.r (by simp [Window.all,Window.right])
  have sub := included heap sep
  have head : s.reg (Exact.cell rItem) = .ptr b.a.addr := by
    simpa [Block.left,endWord,optPtr] using ptr
  change s.heap.lookup _ = _ at ra rc
  let u := (s.put (high 16) (.ptr b.a.addr)).put (high 17) (.ptr b.b.addr)
  let y := (u.put (port 1) (.ptr v.l.addr)).put (high 13) (.ptr v.l.cache)
  let t := (y.put (port 2) (.ptr v.r.addr)).put (high 12) (.ptr v.r.cache)
  have apart' (i j : Fin 32) : high i ≠ port j := apart (laneReg i) _
  have ex : fetch.exec s = some t := by
    simp (disch := first | apply Exact.high_ne;decide | exact apart' _ _ | exact (apart' _ _).symm)
      [fetch,Step.seqList,Step.exec,u,y,t,Store.put,head,ra,rc,next,
        payL,lp,payR,rp,sub _ _ rl,sub _ _ rr,hlc,hrc]
  have pred : leaf b.all (v.left.length-1) = .ptr b.a.addr := by
    rw [←hl]
    simp [Exact.leaf,Block.all,Block.left,Block.right,optPtr]
  have succ : leaf b.all v.left.length = .ptr b.b.addr := by
    rw [←hl]
    simp [Exact.leaf,Block.all,Block.left,Block.right,optPtr]
  refine ⟨_,(Step.sound _ _ ex).1,⟨rfl,?_,?_,?_,?_,?_⟩⟩
  · intro i a b c d _
    change t.reg (high i) = _
    simp [u,y,t,Store.put,Exact.high_ne a,Exact.high_ne b,Exact.high_ne c,Exact.high_ne d,
      show high i ≠ port 1 from apart _ _,show high i ≠ port 2 from apart _ _]
    rfl
  all_goals
    simp (disch := first | apply Fusion.slots_ne;decide | exact apart _ _)
      [bankRegs,Fusion.reg_saved,high,u,y,t,Store.put,pred,succ]

def lookup : ColumnRay.Program :=
  .seq (port 27) (Exact.seekCode true) (fetch.toRoutine (port 27))

theorem lookup_runs (model : Tree24Model root xs phi o) (lab : Labels xs v.all)
    (heap : s.heap = o ∪ f) (sep : o.Disjoint f)
    (args : q.loaded s) (ready : q.ready f) (loc : ∀ a ∈ v.all, TaggedLocator f a)
    (br : Exact.Bracket τ v (q.c.eval τ)) (sign : ∀ a ∈ v.all, Exact.XSign true q τ a)
    (hl : d.lo < v.left.length) (hr : v.left.length ≤ d.hi) (lim : d.hi < xs.length)
    (left : bankRegs s 24 = leaf xs d.lo) (right : bankRegs s 25 = leaf xs d.hi) :
    ∃ t, lookup.Runs s t (d.cost v.left.length + 12) s.size ∧ Found s t xs v := by
  obtain ⟨b,rfl,l,r,lp,rp⟩ := unpack lab
  have le := l.length
  obtain ⟨u,go,k,ptr⟩ := Exact.held_runs (n:=d.small v.left.length + 2) model l r heap
    sep args ready loc (br.partition (w:=true) rfl sign) (by omega : d.lo < b.all.length) lim left right
    (by rw [le];exact Span.near hl hr)
  obtain ⟨t,call,done⟩ := fetch_runs model (k.heap.trans heap) sep lp rp loc le ptr
  exact ⟨_,(Routine.seq_runs _ go call).mono (by unfold Span.cost;omega)
    (max_le le_rfl go.output_size),⟨done.heap.trans k.heap,
      fun i a b c d e => (done.bank i a b c d e).trans (k.bank i e),
      done.pred,done.succ,done.west,done.east⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward

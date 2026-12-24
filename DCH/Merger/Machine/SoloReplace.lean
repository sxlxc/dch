module

public import DCH.Merger.Machine.SoloRetained
import Mathlib.Tactic

/-! One fixed replacement entry with physical dispatch between a
surviving locator and a newly exposed inserted interval. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SoloReplace
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice

abbrev count {n : ℕ} (_ : Link.Bytecode n) := n
abbrev dropN := count (SoloRemoved.text_ false)
abbrev keepN := count SoloRetained.text_
abbrev tail_ := Branch.eitherCode (SoloRemoved.text_ false) SoloRetained.text_
abbrev discardEntry := Link.left keepN (SoloRemoved.start false)
abbrev retainEntry := Link.right dropN SoloRetained.start
def next (i : Label RetainedTest.blocks) := if i=entry RetainedTest.blocks 4 then retainEntry else discardEntry
abbrev text_ := Branch.switchCode (instruction RetainedTest.blocks) tail_ next
abbrev start := Link.left (dropN+keepN) (entry RetainedTest.blocks 0)
abbrev program := standard text_ start
abbrev dropLabel (i : Fin dropN) := Link.right (Fintype.card (Pos RetainedTest.blocks)) (Link.left keepN i)
abbrev keepLabel (i : Fin keepN) := Link.right (Fintype.card (Pos RetainedTest.blocks)) (Link.right dropN i)

theorem rename_comp {A B C} (f : A → B) (g : B → C) (op : Instruction (Fin 10) (Fin 9) A) :
    Link.rename g (Link.rename f op)=Link.rename (g ∘ f) op := by cases op <;> rfl

theorem drop_code (i : Fin dropN) : text_ (dropLabel i)=Link.rename dropLabel (SoloRemoved.text_ false i) := by
  rw [text_,dropLabel,Branch.switch_right,tail_,Branch.either_left,rename_comp]; rfl

theorem keep_code (i : Fin keepN) : text_ (keepLabel i)=Link.rename keepLabel (SoloRetained.text_ i) := by
  rw [text_,keepLabel,Branch.switch_right,tail_,Branch.either_right,rename_comp]; rfl

def install (q : Cell) : List Cell → List Cell
  | [] => []
  | x::xs => (if x.point=q.point then Rebase.withBase q x else x)::xs

def report (q : Cell) (xs : List Cell) := if q.point∈xs.map Cell.point then [] else xs

def released (q : Cell) (xs : List Cell) := if q.point∈xs.map Cell.point ∧ xs.head?.map Cell.base=some q.base then 1 else 2

structure Outcome (m : Memory) (root : ℕ) (pre post : List Cell) (q : Cell) (xs : List Cell)
    (r : CallResult program.machine.State) : Prop where
  call : program.evaluates ⟨start,m.regs,m.heap⟩ r
  result : r.output=(report q xs).map Cell.addr
  source : Thread r.state.heap root (pre++install q xs++post)
  header : r.state.reg 9=.ptr root
  time : r.time≤14*xs.length+41
  peak : r.peak≤m.heap.keys.card+xs.length
  footprint : r.state.heap.keys.card+released q xs=m.heap.keys.card

theorem markPort {m n : Memory} (fr : ∀ i : Fin 10, (i=0 ∨ i=1 ∨ 7 ≤ i.val) → n.regs i=m.regs i) :
    n.regs 0=m.regs 0 ∧ n.regs 1=m.regs 1 ∧ n.regs 9=m.regs 9 := ⟨fr _ (by decide),fr _ (by decide),fr _ (by decide)⟩

theorem entries : entry RetainedTest.blocks 3≠entry RetainedTest.blocks 4 := by
  intro eq
  have h := (Fintype.equivFin (Pos RetainedTest.blocks)).injective eq
  have bad := congrArg Sigma.fst h
  exact (by decide : (3 : Fin 5)≠4) bad

set_option maxHeartbeats 3000000 in
theorem run (I : Inputs) (d : Bool) (legal : I.Legal) (m : Memory) (root : ℕ) (pre post xs : List Cell) (q : Cell)
    (edit : LegalReplace I d q.point (xs.map Cell.point)) (values : I.side d=(pre++q::post).map Cell.point)
    (src : Thread m.heap root (pre++q::post)) (fresh : Chain m.heap 1 xs)
    (apart : (xs.map Cell.addr).Disjoint (root::(pre++q::post).map Cell.addr))
    (p : m.regs 0=.ptr q.addr) (a : m.regs 1=head xs) (h : m.regs 9=.ptr root) :
    ∃ r, Outcome m root pre post q xs r := by
  have old := Chain.hasPayload src.cells (List.mem_append_right _ (List.mem_cons_self (a:=q) (l:=post)))
  obtain ⟨n,tst,same,fr⟩ := RetainedTest.correct legal edit old fresh p a
  obtain ⟨p0,p1,p9⟩ := markPort fr
  have inc := (BaseChain.of_canonical (legal.side_canonical d)).increasing
  rw [values] at inc
  have un : ((pre++q::post).map Cell.point).Nodup := inc.imp (fun lt e => lt.ne (congrArg Prod.fst e))
  by_cases keep : q.point∈xs.map Cell.point
  · have singleton := Solo.retain_one legal edit keep
    cases xs with
    | nil => simp at keep
    | cons x xs =>
      have both := List.cons.inj singleton
      obtain ⟨coord,suf⟩ := both
      obtain rfl : xs=[] := List.map_eq_nil_iff.mp suf
      have begin_ : Trace (machine RetainedTest.blocks) (RetainedTest.At 0 m) (RetainedTest.At 4 n) 10 m.heap.keys.card := by
        simpa [RetainedTest.answer,coord] using tst
      have path := Branch.head tail_ next begin_ (halt RetainedTest.blocks (b:=4) rfl rfl n)
      have prefix_ : Trace program.machine ⟨start,m.regs,m.heap⟩ (Link.liftState (a:=SoloRetained.text_) text_ keepLabel ⟨SoloRetained.start,n.regs,n.heap⟩) 11 m.heap.keys.card := by
        simpa [next,same,Link.liftState,Flow.state] using path
      have mem : x.addr∉root::(pre++q::post).map Cell.addr := fun v => apart (by simp) v
      have new_ := Chain.hasPayload fresh List.mem_cons_self
      obtain ⟨r,ev,out,src',hdr,tm,pk,sz⟩ := SoloRetained.run n root pre post q x (same ▸ src) (same ▸ new_) coord mem un
        (p0.trans p) (p1.trans a) (p9.trans h)
      obtain ⟨v,call,vo,vr,vh,vt,vp⟩ := Branch.continueCall (ca:=SoloRetained.start) (la:=SoloRetained.start) (ra:=SoloRetained.start)
        (cb:=start) (lb:=start) (rb:=start) keepLabel keep_code prefix_ ev
      refine ⟨v,⟨call,by simp [vo,report,out,coord],by simpa [vh,install,coord] using src',vr ▸ hdr,by simp; omega,by simp [same] at pk vp; omega,?_⟩⟩
      simp only [List.map_singleton,List.mem_singleton,List.head?_cons,Option.map_some,Option.some.injEq,released,coord,true_and]
      rw [vh,same] at *
      simpa only [eq_comm] using sz
  · have begin_ : Trace (machine RetainedTest.blocks) (RetainedTest.At 0 m) (RetainedTest.At 3 n) 10 m.heap.keys.card := by
      simpa [RetainedTest.answer,keep] using tst
    have path := Branch.head tail_ next begin_ (halt RetainedTest.blocks (b:=3) rfl rfl n)
    have prefix_ : Trace program.machine ⟨start,m.regs,m.heap⟩ (Link.liftState (a:=SoloRemoved.text_ false) text_ dropLabel ⟨SoloRemoved.start false,n.regs,n.heap⟩) 11 m.heap.keys.card := by
      simpa [next,entries,same,Link.liftState,Flow.state] using path
    rw [List.map_append,List.map_cons] at un
    have before : q.point∉pre.map Cell.point := fun v => (List.nodup_append.mp un).2.2 _ v _ List.mem_cons_self rfl
    have after_ := (List.nodup_cons.mp (List.nodup_append.mp un).2.1).1
    have gone : q.point∉(pre++xs++post).map Cell.point := by simp [before,after_,keep]
    have inst : install q xs=xs := by
      cases xs with
      | nil => rfl
      | cons x xs =>
        have ne : x.point≠q.point := fun eq => keep (eq ▸ List.mem_cons_self)
        simp [install,ne]
    obtain ⟨r,ev,out,src',hdr,tm,pk,sz⟩ := SoloRemoved.run false n root pre post xs q (same ▸ src) (same ▸ fresh) apart gone
      (p0.trans p) (p1.trans a) (p9.trans h)
    obtain ⟨v,call,vo,vr,vh,vt,vp⟩ := Branch.continueCall (ca:=SoloRemoved.start false) (la:=SoloRemoved.start false) (ra:=SoloRemoved.start false)
      (cb:=start) (lb:=start) (rb:=start) dropLabel drop_code prefix_ ev
    exact ⟨v,⟨call,by simp [vo,out,report,keep],by simpa [vh,inst] using src',vr ▸ hdr,by omega,
      by rw [same] at pk; omega,by simpa [vh,released,keep,same] using sz⟩⟩

end DCH.Merger.Physical.SoloReplace

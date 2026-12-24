module

public import DCH.Merger.Machine.BridgeNeighbors

/-! A complete native bridge test from two source-shell cursors and the
facing guards. Candidate coordinates and neighbors are fetched from the
actual field layout on every iteration, including the first. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine SourceSplice
open scoped Classical

abbrev reserved (i : Reg) : Prop := (i.val < 10) ∨ ((16 : ℕ) ≤ i.val ∧ i.val < 40)

def pickAll : List (Fin 6) → Code
  | [] => .skip
  | i::is => .seq (pickAt i) (pickAll is)

theorem Active.frame {s t : Mem} {a b l r z} (base : Active s a b l r z) (held : ∀ i,reserved i→t.reg i=s.reg i) :
    Active t a b l r z :=
  ⟨(held _ (by decide)).trans base.left,(held _ (by decide)).trans base.right,
    (held _ (by decide)).trans base.leftEnd,(held _ (by decide)).trans base.rightEnd,
    (held _ (by decide)).trans base.divider,(held _ (by decide)).trans base.nil_,(held _ (by decide)).trans base.zero⟩

theorem picking (s : Mem) (a b : Position) (l r : Word) (z : ℝ) (active : Active s a b l r z)
    (av : a.Valid s.heap) (bv : b.Valid s.heap) (xs : List (Fin 6)) :
    let cells := neighbors (clipped a false l) (clipped b true r)
    ∃ t,(pickAll xs).exec s=some t ∧ t.heap=s.heap ∧ (∀ i,reserved i→t.reg i=s.reg i) ∧
      ∀ i,t.reg (nodeReg i)=if i∈xs then .ptr (cells i).addr else s.reg (nodeReg i) := by
  let cells := neighbors (clipped a false l) (clipped b true r)
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,rfl,fun _ _ => rfl,fun _ => by simp⟩
  | cons i xs ih =>
    let mid := s.put (nodeReg i) (.ptr (cells i).addr)
    have first : (pickAt i).exec s=some mid := near_cell s a b l r z active av bv i
    have h (k : Reg) (save : reserved k) : mid.reg k=s.reg k := Function.update_of_ne (by
      intro e;subst k;change (10+i.val < 10) ∨ (16 ≤ 10+i.val ∧ _) at save;omega) ..
    obtain ⟨t,tail,heap,keep,out⟩ := ih mid (active.frame h) av bv
    refine ⟨t,by simp only [pickAll,Script.exec,first,Option.bind_some,tail],heap,fun k m => (keep k m).trans (h k m),?_⟩
    intro j;rw [out]
    by_cases here : j∈xs
    · simp [here]
    · by_cases eq : j=i
      · subst j;simp [here,mid,Store.put,cells]
      · have ne : nodeReg j≠nodeReg i := fun e => eq (Fin.ext (by have := congrArg Fin.val e;change 10+j.val=10+i.val at this;omega))
        simp [here,eq,mid,Store.put,Function.update_of_ne ne]

theorem clipped_payload (h : FingerTree.Code.Storage) (a b : Position) (l r : Word) (av : a.Valid h) (bv : b.Valid h) :
    ∀ i,HasPayload h (neighbors (clipped a false l) (clipped b true r) i) := by
  have get {c : Position} (v : c.Valid h) (o : Option Cell) (cert : ∀ p∈o,HasPayload h p) : HasPayload h (o.getD c.point) := by
    cases o with | none => exact v.own | some p => exact cert p rfl
  intro i
  by_cases hl : Word.ptr a.point.addr=l <;> by_cases hr : Word.ptr b.point.addr=r <;> fin_cases i <;>
    simp [neighbors,clipped,hl,hr] <;>
    first | exact av.own | exact bv.own | exact get av _ av.pred | exact get av _ av.succ | exact get bv _ bv.pred | exact get bv _ bv.succ

def test : Code := .seq (pickAll (List.finRange 6)) (.seq sample classifier.script)

theorem test_result (s : Mem) (a b : Position) (l r : Word) (z : ℝ) (active : Active s a b l r z)
    (av : a.Valid s.heap) (bv : b.Valid s.heap) {S T : Finset Point}
    (left : (clipped a false l).model.Valid S) (right : (clipped b true r).model.Valid T)
    (order : (clipped a false l).model.point.1<(clipped b true r).model.point.1) :
    let A := (clipped a false l).model
    let B := (clipped b true r).model
    let cells := neighbors (clipped a false l) (clipped b true r)
    ∃ t,test.exec s=some t ∧ t.heap=s.heap ∧ (∀ i,reserved i→i≠18→t.reg i=s.reg i) ∧
      (∀ i,t.reg (nodeReg i)=.ptr (cells i).addr) ∧ t.reg 18=.scalar (action (direction A B z)) := by
  let cells := neighbors (clipped a false l) (clipped b true r)
  obtain ⟨u,first,heap,low,ns⟩ := picking s a b l r z active av bv (List.finRange 6)
  have n (i) : u.reg (nodeReg i)=.ptr (cells i).addr := by simpa [cells] using ns i
  have orig := clipped_payload s.heap a b l r av bv
  obtain ⟨v,next,h',kept,typed⟩ := sample_all cells z u (heap ▸ orig) ⟨(low _ (by decide)).trans active.divider,n⟩
  have ref : Typed v (values (clipped a false l).model (clipped b true r).model z) := by simpa only [cells,values_eq] using typed
  have zero := (kept 19 (by decide)).trans ((low _ (by decide)).trans active.zero)
  obtain ⟨t,last,h,ans⟩ := classifier.run classifier_small _ v ref zero
  refine ⟨t,by simp only [test,Script.exec,first,next,last,Option.bind_some],h.1.trans (h'.trans heap),?_,?_,?_⟩
  · intro i save ne
    have lt : i.val<40 := by rcases save with q|q <;> omega
    exact (h.2 i lt ne).trans ((kept i lt).trans (low i save))
  · intro i
    have lt : (nodeReg i).val<40 := by change 10+i.val<40;omega
    have ne : nodeReg i≠18 := by intro eq;have := congrArg Fin.val eq;change 10+i.val=18 at this;omega
    exact (h.2 _ lt ne).trans ((kept _ lt).trans (n i))
  · rwa [classifier_correct left right order] at ans

end DCH.Merger.Physical.BridgeCode

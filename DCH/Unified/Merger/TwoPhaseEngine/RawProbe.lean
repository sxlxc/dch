module
public import DCH.Unified.Merger.TwoPhaseEngine.WalkGeneral
public import DCH.Unified.Merger.TwoPhaseEngine.ContactAdvance
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreTwoPhase ColumnRay PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {s : State} {h : Heap} {w : Loc} {τ : Params}
  {T : Finset Point} {H : Finset Shortcut} {a : Point} {n : ℕ} {loc : Point → Loc}

open SymbolicApply
variable {east : Bool} {b : Point}

structure RawPath (east : Bool) (T : Finset Point) (τ : Params) (h : Heap) (loc : Point → Loc) : Prop where
  eval : ∀ a ∈ ClippedChain T ∅, (loc a).eval τ = a
  cache : ∀ a ∈ ClippedChain T ∅, TaggedPointRow h (loc a).cache (loc a).point
  edge : ∀ a b, Arc east T ∅ a b → Contact.DirectLink h east (loc a) (loc b)

def rawProbe (east : Bool) : Machine :=
  .seq (port 27) ((Contact.move east 12 13).toRoutine (port 27)) (Zone.test false true 12)

theorem rawProbe_runs (path : RawPath east T τ h loc)
    (sub : CertRefine.Seed.Contains h s.heap) (cur : At s w (loc a))
    (ready : (Exact.point w).ready h) (arc : Arc east T ∅ a b) (mb : b ∈ ClippedChain T ∅)
    (sign : Exact.XSign true (Exact.point w) τ (loc b)) :
    ∃ t, (rawProbe east).Runs s t (11+Zone.cost false true) s.size ∧ Keep s t ∧
      At t w (loc b) ∧ bankRegs t 13 = .ptr (loc a).cache ∧
      (t.reg (port 14) = t.reg (high 15) ↔ (w.eval τ).1 < b.1) := by
  obtain ⟨u,go,hp,_,next,prev,keep⟩ := Contact.move_runs 12 13 (by decide) cur.1
    (path.edge a b arc) sub
  have at_ : At u w (loc b) := by
    refine ⟨next,(keep _ (by decide) (by decide)).trans cur.2.1,?_⟩
    obtain ⟨one,two,three,four⟩ := cur.2.2
    exact ⟨(keep _ (by decide) (by decide)).trans one,(keep _ (by decide) (by decide)).trans two,
      (keep _ (by decide) (by decide)).trans three,(keep _ (by decide) (by decide)).trans four⟩
  obtain ⟨t,test,k,bit⟩ := Zone.test_runs false true 12 at_.1 (path.cache b mb) at_.2.2
    ready (by rw [hp];exact sub)
  have eq : Zone.compare false true (Exact.point w) (loc b) = true ↔
      ((loc b).eval τ).1 ≤ (w.eval τ).1 := Zone.compare_iff rfl sign
  rw [path.eval _ mb] at eq
  have nil : t.reg (high 15) = .nil := (congrFun k.bank 15).trans at_.2.1
  have call := (Routine.seq_runs (port 27) go test).mono le_rfl (max_le le_rfl go.output_size)
  refine ⟨_,call,⟨k.heap.trans hp,fun j l r => (congrFun k.bank j).trans (keep j l r)⟩,
    ⟨(congrFun k.bank _).trans at_.1,nil,Exact.Query.keep at_.2.2 k.bank⟩,
    (congrFun k.bank _).trans prev,?_⟩
  rw [nil,←Fusion.reg_low,bit,←not_le,←eq]
  simp [Shadow.bit]

theorem rawFound (path : RawPath east T τ h loc) (arc : Arc east T ∅ a b)
    (first : Before east a (w.eval τ).1) (stop : ¬ Before east b (w.eval τ).1)
    (cur : At s w (loc b)) (prev : bankRegs s 13 = .ptr (loc a).cache) :
    Found east T ∅ τ loc w s := by
  refine ⟨_,_,arc,⟨?_,?_,?_⟩,?_,?_⟩
  · have lt := arc.2.2.1
    simpa [ColumnRay.Window.all,ColumnRay.Window.left,ColumnRay.Window.right,
      path.eval _ arc.1,path.eval _ arc.2.1] using lt
  · rw [path.eval _ arc.1]
    cases east
    · exact le_of_not_gt stop
    exact first
  · rw [path.eval _ arc.2.1]
    cases east
    · exact first
    exact lt_of_not_ge stop
  · cases east
    · exact cur.1
    exact prev
  cases east
  · exact prev
  exact cur.1

end DCH.Unified.Merger.TwoPhaseEngine.Wing

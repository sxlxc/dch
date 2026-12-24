module

public import DCH.Hull.ChartSlotVerticalReady
import Mathlib.Tactic

/-! A write footprint for the exact return walk. The chosen directory, source headers, shells and handles can be framed independently of other dormant paths in the same heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

namespace Descent
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Lift (Kept)

variable {s t u : Machine} {m k z frame : Rows 6} {mate : ℕ → ℕ}
  {b parent child leaf last : ℕ}

variable {p : Point} {d : JoinDelete.Physical.Directory} {rows : List ℕ}

/-- These row addresses are disjoint from the strict descendants of this
occurrence and from the terminal header. -/
inductive Protected (H : Rows 9) (rows : List ℕ) : ℕ → ℕ → Prop
  | done {i leaf : ℕ} (owner_ : FingerTree.Code.read H i 2=some (.ptr leaf))
      (away : leaf∉rows) : Protected H rows i 0
  | next {i j n : ℕ} (below : FingerTree.Code.read H i 5=some (.ptr j))
      (away : j∉rows) (rest : Protected H rows j n) : Protected H rows i (n+1)

theorem Protected.change (q : Protected H rows i n)
    (same : ∀i f,f≠(4 : Fin 9) → FingerTree.Code.read K i f=FingerTree.Code.read H i f) :
    Protected K rows i n := by
  induction q with
  | done owner_ away => exact .done ((same _ _ (by decide)).trans owner_) away
  | next below away _ rec_ => exact .next ((same _ _ (by decide)).trans below) away rec_

theorem Written.fixed (q : Written H J i n) (off : Protected H rows i n) :
    ∀a∈rows,J.lookup a=H.lookup a := by
  induction q with
  | stop => exact fun _ _ => rfl
  | @more H K i j n link _ ih =>
    cases off with
    | next down apart tail =>
      have eq := Word.ptr.inj (Option.some.inj (down.symm.trans link))
      cases eq
      have pass := tail.change (K:=setField H j 4 (.ptr i))
        (fun a f ne => Merger.Physical.SharedHandle.read_set_other _ _ _ _ _ _ (.inr ne))
      intro a ha
      have ne : a≠j := fun h => apart (h ▸ ha)
      rw [ih pass a ha]
      cases lk : H.lookup j with
      | none => simp [setField,lk]
      | some row =>
        rw [setField,lk]
        exact Finmap.lookup_insert_of_ne _ ne

theorem Installed.untouched (q : Installed H base node i n leaf last)
    (off : Protected H rows i n) : leaf∉rows := by
  induction q with
  | stop found =>
    cases off with
    | done at_ away =>
      have eq := Word.ptr.inj (Option.some.inj (at_.symm.trans found.origin.1.level))
      exact eq ▸ away
  | more _ _ link _ _ _ ih =>
    cases off with
    | next down away tail =>
      have eq := Word.ptr.inj (Option.some.inj (down.symm.trans link))
      cases eq;exact ih tail

theorem Sent.protected_ (sent : Sent d p H K node i n t) (off : Protected H rows i n) :
    ∀a∈rows,∀f : Fin 9,f≠6 → FingerTree.Code.read K a f=FingerTree.Code.read H a f := by
  obtain ⟨J,leaf,last,u,changed,installed,out,_,written⟩ := sent.result
  have avoid := installed.untouched (off.change changed.same)
  have term := installed.bottom
  intro a ha f ne
  have diff : a≠leaf := fun e => avoid (e ▸ ha)
  rw [out.updated,unlink_read term.origin.1 (Vertical.bottom term)]
  simp [ne,diff,FingerTree.Code.read,written.fixed off a ha]

theorem Sent.payload (sent : Sent d p H K node i n t)
    {c : Merger.Physical.Cell} (src : Merger.Physical.Base H c) :
    ∀f : Fin 9,f=0 ∨ f=1 → FingerTree.Code.read K c.base f=FingerTree.Code.read H c.base f := by
  obtain ⟨J,leaf,last,u,changed,installed,out,_⟩ := sent.result
  obtain ⟨row,lk,x,y⟩ := src
  have term := installed.bottom
  have stop := Vertical.bottom term
  have ne : c.base≠leaf := by
    intro eq
    have h := stop.first
    rw [←eq,changed.same _ _ (by decide),FingerTree.Code.read,lk,Option.map_some,y] at h
    cases h
  intro f hf
  rw [out.updated,unlink_read term.origin.1 stop]
  rcases hf with rfl|rfl
  · simpa using changed.same c.base 0 (by decide)
  · simpa [ne] using changed.same c.base 1 (by decide)

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary

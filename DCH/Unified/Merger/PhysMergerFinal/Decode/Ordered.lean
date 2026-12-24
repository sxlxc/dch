module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Tape
import Mathlib.Tactic

/-! The full dispatcher produces a forest interleaved with unchanged
reverse sites. Evaluation yields one chunk per original queue item,
with all probe outputs in reverse geometric order. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open Mixed.Sweep (Item sites)
variable {items : List (Item S T H)} {ds es : List Signal}
  {done : List SiteData} {prior fresh : List Event} {base frame : Heap}

/-- The relative order of old reverse sites and new turns is retained.
New probe rows bind precisely to the normalized geometric cells. -/
inductive Ordered (τ : Params) (W : EdgeWindows S (discretize T H)) :
    List (Item S T H) → List (Report S T H) → List Signal → Prop
  | nil : Ordered τ W [] [] []
  | previous {z : SiteData} {items : List (Item S T H)} {rs : List (Report S T H)} {xs : List Signal} (more : Ordered τ W items rs xs) :
      Ordered τ W (.previous z :: items) rs (xs ++ [.prior z])
  | scan {j : Job S T H} {m : ℕ} {bs₀ es₀ os₀ gs₀ items₀ rs₀ xs₀}
      (run : CellTrace W j.a j.d j.state bs₀ es₀) (order : Order τ os₀ bs₀ gs₀)
      (more : Ordered τ W items₀ rs₀ xs₀) :
      Ordered τ W (.stationary j m :: items₀) ((bs₀,es₀)::rs₀) (xs₀ ++ gs₀.map Signal.turn)

inductive Traced (τ : Params) (W : EdgeWindows S (discretize T H)) :
    List (Item S T H) → List (Report S T H) → List Signal → Prop
  | nil : Traced τ W [] [] []
  | previous {z : SiteData} {items : List (Item S T H)} {rs : List (Report S T H)} {xs : List Signal} (more : Traced τ W items rs xs) :
      Traced τ W (.previous z :: items) rs (xs ++ [.prior z])
  | scan {j : Job S T H} {m : ℕ} {os₀ fs₀ items₀ rs₀ xs₀}
      (enc : Forest τ W [j] os₀ fs₀) (count : os₀.length = 2*decisions fs₀ + 1)
      (more : Traced τ W items₀ rs₀ xs₀) :
      Traced τ W (.stationary j m :: items₀) (fs₀ ++ rs₀) (xs₀ ++ os₀.map Signal.turn)

theorem Traced.length (a : Traced τ W items rs ds) :
    ds.length = items.length + 2*decisions rs := by
  induction a with
  | nil => rfl
  | previous _ ih => simp only [List.length_append,List.length_cons,List.length_nil];omega
  | scan _ count _ ih =>
    simp only [List.length_append,List.length_cons,List.length_map,decisions,List.map_append,
      List.sum_append] at ih count ⊢
    omega

theorem Traced.evaluate (a : Traced τ W items rs ds) :
    ∃ chunks, chunks.length = items.length ∧
      (∀ s, decode ds s = some (chunks ++ s)) ∧ Ordered τ W items rs chunks.reverse.flatten := by
  induction a with
  | nil => exact ⟨[],rfl,fun _ => rfl,.nil⟩
  | @previous z _ _ _ _ ih =>
    obtain ⟨cs,len,go,ok⟩ := ih
    refine ⟨[.prior z]::cs,by simp [len],?_,?_⟩
    · intro s
      rw [decode_append,go]
      rfl
    rw [List.reverse_cons,List.flatten_append,List.flatten_singleton]
    exact .previous ok
  | @scan j m os fs _ _ _ enc _ _ ih =>
    obtain ⟨cs,len,go,ok⟩ := ih
    cases enc with
    | @cons _ _ os _ bs es gs _ run ord rest =>
      cases rest
      refine ⟨gs.map Signal.turn::cs,by simp [len],?_,?_⟩
      · intro s
        rw [decode_append,go,Option.bind_some,List.nil_append,ord.decode_to]
        rfl
      rw [List.reverse_cons,List.flatten_append,List.flatten_singleton]
      exact .scan run ord ok


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode

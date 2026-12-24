module

public import DCH.Hull.ChartBucketRisePatchPlanRoot
import Mathlib.Tactic

/-! The writable navigation arena of a built page together with its header and extremal records. The binding predicate is kept separate from the writable area. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


open PageSeekMachine (kept_keys)
open NavigationBuildMachine (wrapRow emit states emit_runs)
open PairPage (identical)
variable {base : Rows 4} {A B : Finset ℕ} {p : Ports}
    {src dst : Item α→Ports→ℕ→Prop} {st : Sentinels.Symbolic.RecordKeys.Store α}
    {side lo hi : ℕ}

def sideArea (A : Finset ℕ) (side lo hi : ℕ) := Insert.insert side (Insert.insert lo (Insert.insert hi A))

structure Plate (addr : α→ℕ) (src : Item α→Ports→ℕ→Prop) (h : Rows 4)
    (st : Sentinels.Symbolic.RecordKeys.Store α) (p : Ports) (A : Finset ℕ) (side lo hi : ℕ) : Prop where
  floor : Foot addr src h st.dir p A
  side_ : h.lookup side=some (ρ (.ptr p.node) (.scalar (st.arity:ℝ)) (.ptr lo) (.ptr hi))
  low : h.lookup lo=some (endpointRow p.low (.ptr side))
  high : h.lookup hi=some (endpointRow p.high .nil)
  sep : side≠lo ∧ side≠hi ∧ lo≠hi
  fresh : side∉A ∧ lo∉A ∧ hi∉A

theorem Plate.live (made : Plate addr src h st p A side lo hi) : sideArea A side lo hi ⊆ h.keys :=
  Finset.insert_subset (Finmap.mem_of_lookup_eq_some made.side_)
    (Finset.insert_subset (Finmap.mem_of_lookup_eq_some made.low)
      (Finset.insert_subset (Finmap.mem_of_lookup_eq_some made.high) made.floor.live))

theorem Plate.move (made : Plate addr src h st p A side lo hi)
    (pass : ∀i∈sideArea A side lo hi,k.lookup i=h.lookup i)
    (provide : ∀e∈PageCollectMachine.items st.dir,∀v arg,src e v arg → dst e v arg) :
    Plate addr dst k st p A side lo hi := by
  refine ⟨made.floor.move ?_ provide,(pass _ ?_).trans made.side_,(pass _ ?_).trans made.low,
    (pass _ ?_).trans made.high,made.sep,made.fresh⟩
  · exact fun i hi => pass i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)))
  all_goals simp [sideArea]

theorem Plate.mono (made : Plate addr src h st p A side lo hi) (keep : Kept h k) :
    Plate addr src k st p A side lo hi := by
  apply made.move _ (fun _ _ _ _ rd => rd)
  intro i hit
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (made.live hit)
  exact (keep _ _ rd).trans rd.symm

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch

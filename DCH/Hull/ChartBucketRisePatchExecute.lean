module

public import DCH.Hull.ChartBucketRisePatchChoose
import Mathlib.Tactic

/-! Run the singleton return directly from a canonical resident page and the real search zipper. The old entry can have lost its entire external payload. -/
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


open PairPage (mask mask_keep mask_lookup mask_keys)
open NavigationBuildMachine (Bounds)
open QueryPageMachine (directory)
open BTree.Addressed.DirectoryMachine (Stored)
local notation "nodes" => PageCollectMachine.items

variable {L R p : Ports} {src dst : Item α → Ports → ℕ → Prop} {A B : Finset ℕ}
  {base : Rows 4} {arg : ℕ} {e : Item α}


variable {fs : List (Page.Frame α)} {old : Item α} {R₀ : Finset ℕ} {ptr : Word}
local notation "prevs" => NavigationRepairFocus.prior
local notation "nexts" => NavigationRepairFocus.following

theorem Foot.prepare (s : Mem) (lay : Foot addr src h (Page.close fs (.tip old)).ret p A)
    (same : ∀i∈A,s.heap.lookup i=h.lookup i) (unchanged : addr old.data=addr e.data)
    (base_ : Kept base s.heap) (off : Disjoint base.keys (R₀∪A))
    (other : ∀z∈prevs fs++nexts fs,∀v arg,src z v arg → Supply addr slot fb tag base z v arg)
    (fresh : Bounds addr slot fb tag base e)
    (raw : Raw s.heap ptr fs R₀) (separate : Disjoint R₀ A)
    (entry : Entry s p.node p.low p.high (addr e.data) ptr) :
    ∃leaf C,Insert.insert leaf C⊆A ∧ Prepared addr slot fb tag s fs e p.node leaf R₀ C := by
  have safe := Finset.disjoint_union_right.mp off
  obtain ⟨leaf,marks,C,small,absent,⟨d,arg,tip⟩,plan⟩ := lay.focus safe.2 other
  have mem := small (Finset.mem_insert_self ..)
  have clear : ∀i∈A,(mask s.heap R₀).lookup i=h.lookup i := by
    intro i hi
    rw [mask_lookup,ite_eq_right (fun hit => Finset.disjoint_left.mp separate hit hi),same i hi]
  have lower_ : Kept base (mask s.heap R₀) := restrict base_ safe.1
  rw [unchanged] at tip
  refine ⟨leaf,C,small,ptr,p.low,p.high,marks,raw,
    ⟨⟨_,_,(clear _ mem).trans tip⟩,absent,fresh.mono (restrict lower_ (safe.2.mono_right small))⟩,
    plan _ ?_ (restrict lower_ (safe.2.mono_right (Finset.singleton_subset_iff.mpr mem))),entry⟩
  intro i hi ne
  simp [mask_lookup,ne,show i∉R₀ from fun hit => Finset.disjoint_left.mp separate hit hi,same i hi]

theorem Foot.repair_runs (s : Wide) (st : Sentinels.Symbolic.RecordKeys.Store α) (g : ℕ)
    (query : Key) (canonical : NavigationTraversal.Canonical st.dir)
    (lay : Foot addr src h st.dir p A) (same : ∀i∈A,(lower s).heap.lookup i=h.lookup i)
    (unchanged : addr (st.dir.seek query []).ret.1.entry.data=addr e.data)
    (base_ : Kept base (lower s).heap) (off : Disjoint base.keys (R₀∪A))
    (other : let fs := (st.dir.seek query []).ret.1.path
      ∀z∈prevs fs++nexts fs,∀v arg,src z v arg → Supply addr slot fb tag base z v arg)
    (fresh : Bounds addr slot fb tag base e)
    (raw : Raw (lower s).heap ptr (st.dir.seek query []).ret.1.path R₀) (separate : Disjoint R₀ A)
    (entry : Entry (lower s) p.node p.low p.high (addr e.data) ptr) :
    let f := (st.dir.seek query []).ret.1
    let answer := st.repair g f (.one e)
    ∃t dir leaf C,edit.Runs s t (40*answer.time) s.size ∧
      answer.ret=.one ⟨st.arity,dir⟩ ∧ Insert.insert leaf C⊆A ∧
      Mutation s.heap t.heap (changed leaf R₀ C) ∧
      Updated addr slot fb tag (lower s) (lower t) dir p.node (changed leaf R₀ C) := by
  let f := (st.dir.seek query []).ret.1
  have backed : (Page.close f.path (.tip f.entry)).ret=st.dir :=
    NavigationRepairFocus.reconstruct query canonical []
  have local_ : Foot addr src h (Page.close f.path (.tip f.entry)).ret p A := backed ▸ lay
  obtain ⟨leaf,C,sub,loaded⟩ := local_.prepare (lower s) same unchanged base_ off other fresh raw separate entry
  obtain ⟨t,dir,run,ret,memory,out⟩ := singleton_runs s st g f loaded
  exact ⟨t,dir,leaf,C,run,ret,sub,memory,out⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch

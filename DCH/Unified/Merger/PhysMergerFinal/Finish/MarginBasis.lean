module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutSelection
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}


open Start Retiring
open DisjointCoreWindow.TaggedLane
variable {job : Start.Work root I J K G u b flip p xs h f src out}

/-- The portions of the old heap still live when the crossing pass starts.
The optional heap records the original phase II archive if the window grew. -/
structure Basis (job : Start.Work root I J K G u b flip p xs h f src out) where
  ext : Heap
  stock : Bool → List SiteData
  prior : Option Heap
  sub : ext.keys ⊆ job.ext.keys
  keep : ∀ d, (stock d).Sublist (job.data.archive d)
  heads : SpineFront.ExteriorArchives {job.data with archive := stock} ext root
  root_row : ∀ r, job.ext.lookup root = some r → ∃ q, ext.lookup root = some q ∧
    ∀ j : Fin 10, j ≠ 4 → j ≠ 5 → q j = r j
  cut : ∀ d, ∀ c ∈ surviving job d, ∀ i ∈ c.ids, ext.lookup i = job.ext.lookup i
  nodes : ∀ v ∈ job.data.all, ext.lookup v.node = job.ext.lookup v.node
  index : ∀ v ∈ job.data.all, ∀ u, ViewIndex job.ext v u (MaskedAt job.x h v) →
    ext.lookup u.addr = job.ext.lookup u.addr
  limbs_in : ∀ d, Built job → PerturbedEdit I K b p xs J G flip → limbs job d ⊆ ext.keys
  site : ∀ d, ∀ z ∈ stock d, ∀ i ∈ z.ids, i ∈ job.ext → i ∈ ext
  away : ∀ i, i ≠ root → i ∉ job.data.both.flatMap SiteData.ids →
    ext.lookup i = job.ext.lookup i

namespace Basis

def original (job : Start.Work root I J K G u b flip p xs h f src out) : Basis job where
  ext := job.ext
  stock := job.data.archive
  prior := none
  sub := Finset.Subset.refl _
  keep _ := List.Sublist.refl _
  heads := job.post.chains
  root_row _ rd := ⟨_,rd,fun _ _ _ => rfl⟩
  cut _ _ _ _ _ := rfl
  nodes _ _ := rfl
  index _ _ _ _ := rfl
  limbs_in d actual edit := (view_ext actual edit d).live
  site _ _ _ _ _ m := m
  away _ _ _ := rfl

def capacity (basis : Basis job) (n m : ℕ) := if basis.prior.isSome then m else n

variable (bg : Basis job) {v : Loc} {d : Bool} {i : ℕ} {c : Cut}

theorem smaller (m : i ∈ bg.ext) : i ∈ job.ext :=
  Finmap.mem_keys.mp (bg.sub (Finmap.mem_keys.mpr m))

theorem disjoint : bg.ext.Disjoint f :=
  fun _ m => job.post.disjoint _ (bg.smaller m)

theorem addr (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (m : v ∈ job.data.lane d) : v.addr ∈ bg.ext :=
  Finmap.mem_keys.mp (bg.limbs_in d actual edit (limb_loc m List.mem_cons_self))

theorem cache (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (m : v ∈ job.data.lane d) : v.cache ∈ bg.ext :=
  Finmap.mem_keys.mp (bg.limbs_in d actual edit (limb_loc m (by simp)))

theorem live_cuts (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (m : c ∈ job.data.cuts d) (n : i ∈ c.ids) : i ∈ bg.ext.keys := by
  obtain ⟨z,mz,ad,l,r⟩ := job.post.model.cuts d c m
  exact bg.limbs_in d actual edit (limb_cut (c:=z) mz (by simpa only [Cut.ids,ad,l,r] using n))

end Basis

end DCH.Unified.Merger.PhysMergerFinal.Finish

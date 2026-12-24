module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationReplay
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedCurrent
import Mathlib.Tactic

/-! The publication hull is the physical splice, with vertices named by the updated lane addresses. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}

namespace Predict
variable (fc : Predict q c ids x tags)
include fc

theorem carried : IndexedHull.Carried job.data x := by
  intro d v m
  rw [fc.projection.lane]
  exact ⟨_,List.mem_map_of_mem m,rfl,rfl,rfl⟩

theorem source : ∀ d, (x.lane d).map Loc.point = DisjointCore.source J G d := by
  intro d
  rw [fc.projection.lane,←job.post.model.src,List.map_map]
  rfl

theorem lanes : ∀ᶠ t in levels, ∀ d, (x.lane d).map (Loc.eval t) = (painted t J G).side d := by
  filter_upwards [job.post.model.exact] with t geom
  intro d
  rw [fc.projection.lane,←(geom d).2.1,List.map_map]
  rfl

theorem distinct (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ t in levels, (x.all.map (Loc.eval t)).Nodup := by
  filter_upwards [lanes fc,TieBookWrapper.padded edit.pivot.2.2.2 G] with t lane ok
  rw [Data.all,List.map_append,lane,lane]
  refine List.nodup_append.mpr ⟨?_,?_,?_⟩
  · change (painted t J G).left.Nodup
    rw [ok.legal.1];exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
  · change (painted t J G).right.Nodup
    rw [ok.legal.2];exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
  intro a ma _ mb rfl
  exact Finset.disjoint_left.mp ok.apart (List.mem_toFinset.mpr ma) (List.mem_toFinset.mpr mb)

omit fc in
theorem agree {t : Params} (nd : (x.all.map (Loc.eval t)).Nodup) {l r : List Loc}
    (ml : l ⊆ x.all) (mr : r ⊆ x.all)
    (eq : l.map (Loc.eval t) = r.map (Loc.eval t)) : l = r := by
  induction l generalizing r with
  | nil => simpa using eq
  | cons a l ih =>
    cases r with
    | nil => simp at eq
    | cons b r =>
      obtain ⟨e,h⟩ := List.cons.inj eq
      exact congr (congrArg List.cons (List.inj_on_of_nodup_map nd (ml List.mem_cons_self)
        (mr List.mem_cons_self) e))
        (ih (fun _ m => ml (.tail _ m)) (fun _ m => mr (.tail _ m)) h)

theorem identify (edit : PerturbedEdit I K b p xs J G flip) (D : Directory)
    (inside : x.hull ⊆ x.all)
    (visible : ∀ᶠ t in levels, x.hull.map (Loc.eval t) = (painted t J G).visible) :
    ∃ u', IndexedHull.Names x J G u' ∧ (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧
      IndexedHull.Updated job.x x c.win D I J K G p u u' := by
  obtain ⟨u',ys,names,keep,ok⟩ := c.read.current edit D (carried fc) (source fc)
  obtain ⟨t,nd,known,l,m,n,eq,sp⟩ :=
    ((distinct fc edit).and (visible.and (rimSplice edit ok.2.2.2.2))).exists
  have agree' : ys.map (Loc.eval t) = x.hull.map (Loc.eval t) := by
    change ys = _ at eq
    rw [eq,List.map_append,List.map_append,known,sp]
  obtain rfl := agree nd ok.1 inside agree'
  exact ⟨_,names,keep,ok⟩

end Predict
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish

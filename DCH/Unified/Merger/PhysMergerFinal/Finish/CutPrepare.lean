module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutMarks
import Mathlib.Tactic

/-! Connect a physical renewal preparation to the post-edit locator and
shortcut lists. The only geometric mark hypothesis concerns retained
old marks lying inside freshly issued shortcuts. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}

open Start DisjointCoreBack DisjointCoreCreate RenewPrep MergerBands SymbolicCreate
variable {src out : Memory} {job : Work root I J K G u b flip p xs h f src out}
  {pre tail : List Loc} {left right : List Cut} {w : Renew.Window}

open TieBookWrapper (Mem)
open BackChain

variable {m : Mem} {feed : Sources} {kept : List Cut}

def Prepared (m : Mem) (root : ℕ) (d : Bool) (feed : Sources) (w : Renew.Window)
    (left cs right kept : List Cut) (vs tail : List Loc) : Prop :=
  ∃ (t : Mem) (a : Preparation (cutHeadField d) d t),
    walk.Runs m t (7*cs.length+1) m.size ∧ t.heap.keys = m.heap.keys ∧
    (∀ i : Fin 16, i ≠ 0 → t.reg i = m.reg i) ∧
    a.work = feed.work (hook root left right) cs vs t.heap ∧ a.cs = cs ∧
    a.kept = kept ∧ a.vs = vs ∧ a.hook = hook root left right ∧ a.w = w ∧
    a.base = retained m.heap cs ∧ a.after_ = successor vs tail

theorem prepare_local (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (legal : J.Legal) (sub : HeapSub job.ext m.heap) (clear : Exposed job d vs)
    (pieces : surviving job d = left ++ cs ++ right)
    (span : job.data.lane d = pre ++ vs ++ tail)
    (pts : w.vertices = vs.map Loc.point) (pool : ∃ U, w.InPool U)
    (apart : ∀ᶠ τ in levels, NoCollisions vs cs w.result.2 τ)
    (feeds : Scans feed d (trimmed (retained m.heap cs) vs) w kept)
    (cur : m.reg 0 = cutStart cs (right.map Cut.addr).head?)
    (stop : m.reg 10 = front (right.map Cut.addr)) (nil : m.reg 8 = .nil) :
    Prepared m root d feed w left cs right kept vs tail := by
  have a := surviving_shadow actual edit d
  have deck : Shadow root d (surviving job d) m.heap :=
    a.trans ⟨fun _ rd => ⟨_,sub _ _ rd,fun _ _ => rfl⟩,
      fun _ _ _ rd => ⟨_,sub _ _ rd,fun _ _ => rfl⟩⟩
  have inc : cs ⊆ surviving job d := by intro c mc; simp [pieces,mc]
  have defs : Cuts.Definitions m.heap cs := fun c mc =>
    let rd := surviving_definitions job d c (inc mc)
    ⟨sub _ _ rd.1,sub _ _ rd.2⟩
  rw [pieces] at deck
  obtain ⟨_,split,inv,cut,points,fence⟩ := deck.cutout defs
  exact prepare cut split inv points fence (lane_data a inc sub clear span legal pts pool apart)
    feeds cur stop nil

def bareWindow (vs : List Loc) : Renew.Window := ⟨[],[],vs.map Loc.point,[]⟩

theorem bare_pool (span : job.data.lane d = pre ++ vs ++ tail) :
    (bareWindow vs).InPool J.points := by
  refine ⟨by simp [bareWindow],by simp [bareWindow],?_,by simp [bareWindow]⟩
  intro q mq
  apply CutList.active_source (I:=J) (b:=d) (K:=G) (Finset.Subset.refl _)
  rw [←job.post.model.src]
  exact List.map_subset Loc.point (sub_lane span).subset mq

theorem prepare_bare (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (legal : J.Legal) (sub : HeapSub job.ext m.heap) (clear : Exposed job d vs)
    (pieces : surviving job d = left ++ cs ++ right)
    (span : job.data.lane d = pre ++ vs ++ tail)
    (cur : m.reg 0 = cutStart cs (right.map Cut.addr).head?)
    (stop : m.reg 10 = front (right.map Cut.addr)) (nil : m.reg 8 = .nil) :
    Prepared m root d empty (bareWindow vs) left cs right [] vs tail := by
  refine prepare_local actual edit legal sub clear pieces span rfl ⟨_,bare_pool span⟩ ?_
    (bare _ _ _) cur stop nil
  exact Eventually.of_forall fun _ _ _ _ _ _ _ h => False.elim (List.not_mem_nil h)

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish

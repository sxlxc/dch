module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveDossier
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossAssembly
import Mathlib.Tactic

/-! Transport ordinary references across the lane and cut metadata updates. -/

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


open DisjointCoreCreate Relabel Refine
namespace ArchiveNames

variable {z : SiteData} {d : Bool} {e : BoundRec} {x x' : Data} {tags : Links}
  {v : Loc} {vs : List Loc} {w : Option Loc} {rt : Option ℕ} {c : Cut}

def CarriesCut (x' : Data) (tags : Links) (d : Bool) (c : Cut) :=
  ∃ v ∈ x'.cuts d, v.addr = c.addr ∧ v.left = loc tags c.left ∧ v.right = loc tags c.right

def CarriesCuts (x x' : Data) (tags : Links) :=
  ∀ d, ∀ c ∈ x.cuts d, CarriesCut x' tags d c

theorem map_ray (shape : x'.lane d = (x.lane d).map (loc tags))
    (cuts : CarriesCuts x x' tags) (ray : Wing.RayHit x d v w rt) :
    Wing.RayHit x' d (loc tags v) (w.map (loc tags)) rt := by
  cases ray with
  | edge adj =>
    obtain ⟨pre,post,eq⟩ := adj
    exact .edge ⟨pre.map (loc tags),post.map (loc tags),by simp [shape,eq]⟩
  | cut mc =>
    obtain ⟨u,mu,eq,l,r⟩ := cuts _ _ mc
    rw [Option.map_some,←l,←r,←eq]
    exact .cut mu
  | wall ext =>
    refine .wall ?_
    rw [shape,List.head?_map,List.getLast?_map]
    rcases ext with ext|ext
    · exact .inl (by rw [ext];rfl)
    exact .inr (by rw [ext];rfl)

theorem map_end (shape : ∀ d, x'.lane d = (x.lane d).map (loc tags))
    (cuts : CarriesCuts x x' tags) (src : EndAt x d e) :
    EndAt x' d (Incident.bound tags e) := by
  have mem {d} {v : Loc} (m : v ∈ x.lane d) : loc tags v ∈ x'.lane d := by
    rw [shape];exact List.mem_map_of_mem m
  have lines {l} (ml : l ∈ (Incident.bound tags e).line) : ∃ o ∈ e.line, Incident.line tags o = l :=
    Option.map_eq_some_iff.mp ml
  rcases src with ⟨m,k,ls⟩|⟨k,⟨m,orig⟩,ray⟩
  · refine .inl ⟨mem m,k,?_⟩
    intro l ml
    obtain ⟨o,mo,rfl⟩ := lines ml
    obtain ⟨a,b,lo,hi,rt⟩ := ls o mo
    exact ⟨mem a,mem b,by simp [Incident.line,lo],by simp [Incident.line,hi],rt⟩
  refine .inr ⟨k,⟨mem m,?_⟩,?_⟩
  · intro l ml
    obtain ⟨o,mo,rfl⟩ := lines ml
    exact ⟨mem (orig _ mo).1, mem (orig _ mo).2⟩
  intro l ml
  obtain ⟨o,mo,rfl⟩ := lines ml
  obtain ⟨v,hv,hit⟩ := ray _ mo
  exact ⟨loc tags v,by simp [Incident.line,hv],map_ray (shape _) cuts hit⟩

theorem map_site (shape : ∀ d, x'.lane d = (x.lane d).map (loc tags))
    (cuts : CarriesCuts x x' tags) (src : Referenced x d z) :
    Referenced x' d (Incident.site tags z) := by
  refine ⟨src.polarity,?_,map_end shape cuts src.lo,map_end shape cuts src.hi,?_⟩
  · rw [shape];exact src.span.map (loc tags)
  exact List.forall₂_map_right_iff.mpr src.keys

end ArchiveNames
end DCH.Unified.Merger.PhysMergerFinal.Finish

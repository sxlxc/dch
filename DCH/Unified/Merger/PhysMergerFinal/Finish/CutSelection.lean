module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutEffect
import Mathlib.Tactic

/-! An interval choice determines the physical cut entry, predecessor,
successor, saved lane tail, and all six producer banks. -/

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

structure Choice (job : Work root I J K G u b flip p xs h f src out) (d : Bool) where
  left : List Cut
  cs : List Cut
  right : List Cut
  pre : List Loc
  vs : List Loc
  tail : List Loc
  pieces : surviving job d = left ++ cs ++ right
  span : job.data.lane d = pre ++ vs ++ tail

namespace Choice
variable {z : Choice job d}

theorem inc (z : Choice job d) : z.cs ⊆ surviving job d := by
  intro c mc
  simp [z.pieces,mc]

def entry (z : Choice job d) := hook root z.left z.right

def fingers (z : Choice job d) : Fin 16 → Word := cutReg z.entry z.cs

structure Input (z : Choice job d) where
  window : Renew.Window
  feed : Sources
  kept : List Cut
  pts : window.vertices = z.vs.map Loc.point
  pool : ∃ U, window.InPool U
  apart : ∀ᶠ τ in levels, NoCollisions z.vs z.cs window.result.2 τ

def blank (z : Choice job d) : z.Input :=
  ⟨bareWindow z.vs,empty,[],rfl,⟨_,bare_pool z.span⟩,
    Eventually.of_forall fun _ _ _ _ _ _ _ h => False.elim (List.not_mem_nil h)⟩

def Input.read (a : z.Input) (g : Heap) :=
  Scans a.feed d (trimmed (retained g z.cs) z.vs) a.window a.kept

theorem blank_read (z : Choice job d) (g : Heap) : z.blank.read g := bare _ _ _

structure Stored (z : Choice job d) (g : Heap) : Prop where
  view : View job d g
  clean : Clean g z.cs

theorem Stored.move (a : z.Stored g) (same : Agrees g k (limbs job d)) : z.Stored k := by
  refine ⟨a.view.move same,?_⟩
  intro i m
  obtain ⟨_,rd,eq⟩ := a.clean i m
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  exact ⟨_,(same _ (limb_cut (z.inc mc) List.mem_cons_self)).trans rd,eq⟩

theorem Stored.sub (a : z.Stored g) (sub : HeapSub g k) : z.Stored k := by
  apply a.move
  intro i m
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (a.view.live m))
  exact (sub _ _ lk).trans lk.symm

theorem unclipped (z : Choice job d) (base : View job d job.ext) (a : View job d g) :
    Visible job d (retained g z.cs) := by
  intro v mv
  obtain ⟨lo,hi⟩ := locator_off base.deck mv z.inc
  exact ⟨(Arena.clearedRows_lookup ..).trans ((ite_eq_right lo).trans (a.lane v mv).1),
    (Arena.clearedRows_lookup ..).trans ((ite_eq_right hi).trans (a.lane v mv).2)⟩

theorem lane (a : z.Input) (base : View job d job.ext) (vis : View job d g) (legal : J.Legal)
    (clear : Exposed job d z.vs) :
    LaneData (retained g z.cs) z.vs z.cs a.window (successor z.vs z.tail) := by
  have points := z.unclipped base vis
  obtain ⟨τ,ord,safe⟩ := ((sorted z.span legal).and a.apart).exists
  refine ⟨next_saved points z.span,path points z.span,a.pts,Back.nodup ord,cache_cut z.span,
    by rw [←a.pts]; exact fresh_ends _,a.pool,?_⟩
  intro v mv r rd
  have live := (sub_lane z.span).subset mv
  have tag := (locate_mark points live rd).resolve_right (fun h => clear _ mv h.2)
  cases e : v.shortcut with
  | none => exact .inl (by rw [tag,e];rfl)
  | some j =>
    have mj : j ∈ v.shortcut := e
    refine .inr ⟨j,by rw [tag,e];rfl,?_⟩
    by_cases old : j ∈ z.cs.map Cut.addr
    · exact .inl old
    obtain ⟨c,mc,eq⟩ := job.post.targets d v live j mj
    have member := member_surviving job mc
    rw [eq] at member
    have off := (live_owner base.deck z.inc member old).1
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp member
    obtain ⟨_,lk,_,flag,_⟩ := vis.deck.payload mc
    have hit : (retained g z.cs).lookup c.addr = some _ :=
      (Arena.clearedRows_lookup ..).trans ((ite_eq_right off).trans lk)
    obtain ⟨_,ptr,fields⟩ := read_update hit (laneTail z.vs) 1 .nil
    exact .inr ⟨⟨_,ptr,by simp +decide [fields,flag]⟩,
      safe_marks z.span ord safe v mv mj old⟩

end Choice
end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish

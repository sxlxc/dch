module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutReplay
import Mathlib.Tactic

/-! A prepared window can retain a small persistent frame. All lane
links, mark targets and cut fences belong to the two physical decks.
Additional descriptor rows may be included by the caller. -/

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

variable {low_ : Choice job false} {high_ : Choice job true}

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {west : low_.Input} {east : high_.Input} {m : Mem}
  {sd : Bool} {z' : Choice job d} {j : Fin 10}


namespace Choice
variable {z : Choice job d} {input : z.Input} {q : Preparation (cutHeadField d) d m}
  {X : Finset ℕ}


def part (q : Preparation j d m) (X : Finset ℕ) :=
  let base := trimmed q.base q.vs
  Arena.clearedRows base (base.keys \ X).toList

theorem part_keep (q : Preparation j d m) (X : Finset ℕ) :
    Agrees (trimmed q.base q.vs) (part q X) X := by
  intro i mi
  simp [part,Arena.clearedRows_lookup,mi]

theorem part_sub (q : Preparation j d m) (X : Finset ℕ) :
    HeapSub (part q X) (trimmed q.base q.vs) := by
  intro i r rd
  simp only [part,Arena.clearedRows_lookup] at rd
  split at rd
  · contradiction
  exact rd

theorem part_keys (q : Preparation j d m) (X : Finset ℕ) :
    (part q X).keys ⊆ X := by
  intro i m
  simp [part,Arena.clearedRows_keys] at m
  tauto

theorem keep_lane {stop : Word}
    (keep : Agrees h g X) (locs : ∀ v ∈ vs, v.addr ∈ X ∧ v.cache ∈ X)
    (a : RenewPrep.Lane h stop vs) : RenewPrep.Lane g stop vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨⟨_,lk,p,n⟩,⟨_,rd,pt⟩,off,tail⟩ := a
    have m := locs _ List.mem_cons_self
    exact ⟨⟨_,(keep _ m.1).trans lk,p,n⟩,⟨_,(keep _ m.2).trans rd,pt⟩,off,
      ih (fun _ n => locs _ (.tail _ n)) tail⟩

theorem Fits.regs (a : Fits input q) :
    q.m.reg 0 = input.feed.markers ∧ q.m.reg 10 = input.feed.endMarkers ∧
    q.g.reg 0 = input.feed.guards ∧ q.g.reg 10 = input.feed.endGuards ∧
    q.b.reg 0 = input.feed.gaps := by
  have bank := congrArg Store.reg a.bank
  exact ⟨congrFun bank (scanSrc (Fin.castAdd 32 (Banks.right 16 16 0))),
    congrFun bank (scanSrc (Fin.castAdd 32 (Banks.right 16 16 10))),
    congrFun bank (scanSrc (Banks.right 32 32 (Fin.castAdd 16 0))),
    congrFun bank (scanSrc (Banks.right 32 32 (Fin.castAdd 16 10))),
    congrFun bank (scanSrc (Banks.right 32 32 (Banks.right 16 16 0)))⟩

theorem Fits.reads (a : Fits input q) (original : View job d job.ext) (stored : z.Stored m.heap)
    (sub : limbs job d ⊆ X) (scans : Scans input.feed d (part q X) input.window input.kept) :
    Replay.Reads q (part q X) := by
  have keep := part_keep q X
  have loc (v) (mv : v ∈ q.vs) : v ∈ job.data.lane d :=
    (sub_lane z.span).subset (a.vertices ▸ mv)
  have names (v) (mv : v ∈ q.vs) : v.addr ∈ X ∧ v.cache ∈ X :=
    ⟨sub (limb_loc (loc v mv) (by simp)),sub (limb_loc (loc v mv) (by simp))⟩
  obtain ⟨m₀,m₁,g₀,g₁,b₀⟩ := a.regs
  have root : q.hook.root ∈ X := by rw [a.fences]; exact sub (Finset.mem_insert_self ..)
  refine ⟨part_sub q X,⟨keep_lane keep names q.input.scratch.lane,
    q.input.scratch.vertices,q.input.scratch.points,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [m₀,m₁,a.window]
    exact scans.markers
  · rw [g₀,g₁,a.window,a.kept]
    exact scans.guards
  · rw [b₀,a.window]
    exact scans.gaps
  · exact Finmap.mem_keys.mpr (keep.mem root (by
      rw [←Finmap.mem_keys,trimmed,updField_keys];exact q.input.root))
  · intro i e
    have key : i ∈ X := by
      rw [a.fences] at e
      obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? (show
        (z.left.map Cut.addr).getLast? = some i from e))
      exact sub (limb_cut (c:=c) (by simp [z.pieces,mc]) List.mem_cons_self)
    exact Finmap.mem_keys.mpr (keep.mem key (by
      rw [←Finmap.mem_keys,trimmed,updField_keys];exact q.input.pre i e))
  · intro i e
    have key : i ∈ X := by
      rw [a.fences] at e
      obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (List.mem_of_head? (show
        (z.right.map Cut.addr).head? = some i from e))
      exact sub (limb_cut (c:=c) (by simp [z.pieces,mc]) List.mem_cons_self)
    exact Finmap.mem_keys.mpr (keep.mem key (by
      rw [←Finmap.mem_keys,trimmed,updField_keys];exact q.input.post i e))
  · intro i e
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? e)
    exact Finmap.mem_keys.mpr (keep.mem (names v mv).1 (by
      rw [←Finmap.mem_keys,trimmed,updField_keys];exact q.input.last _ e))
  intro v mv r lk
  have rd := part_sub q X _ _ lk
  rcases q.input.marks v mv r rd with nil | ⟨i,ptr,old | ⟨⟨_,target,tag⟩,away⟩⟩
  · exact .inl nil
  · exact .inr ⟨i,ptr,.inl old⟩
  have hit : i ∈ v.shortcut := by
    rw [a.persistent] at rd
    rcases locate_mark (z.unclipped original stored.view) (loc v mv) rd with tag|⟨tag,_⟩
    · rw [tag] at ptr
      cases e : v.shortcut <;> simp [e,optPtr] at ptr ⊢
      exact ptr
    rw [tag] at ptr
    contradiction
  obtain ⟨c,mc,eq⟩ := job.post.targets d v (loc v mv) i hit
  have mem := member_surviving job mc
  rw [eq] at mem
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mem
  exact .inr ⟨_,ptr,.inr ⟨⟨_,(keep _ (sub (limb_cut mc List.mem_cons_self))).trans target,tag⟩,away⟩⟩

theorem Fits.blank_reads (a : Fits z.blank q) (original : View job d job.ext)
    (stored : z.Stored m.heap) : Replay.Reads q (part q (limbs job d)) :=
  a.reads original stored (Finset.Subset.refl _) (bare ..)

end Choice
end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish

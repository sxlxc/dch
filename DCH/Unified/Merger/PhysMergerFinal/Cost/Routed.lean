module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.SameContacts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Filter MergerBands
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open CertRefine.Seed (Contains)
open scoped Classical

variable {h : Heap} {i j : ℕ} {d : Bool} {τ : PerturbCmp.Params}
open Set
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreBack LocalSearch
open MergerReplace.Search (model atAddr node)
variable {A : Inputs} {g : Heap} {e : Point} {vs rest l r : List Loc}
  {F : Fence} {links : Links} {v : Loc} {y : Word}
open SymbolicBridgeSearch
open GuardWindowBridge Schedule
variable {S T : Finset Point} {L R : List Loc} {a c : Links} {Z : SymSep}
variable {x : Data} {pool : Finset Point} {item : Event} {u : Loc} {d' : Bool}
variable {jump : Bypasses} {phy : Heap}

theorem Crossing.west_secure (cross : Crossing x g pool A item τ d l r)
    (tags : ∀ d, Tagged g (x.lane d) (jump d)) (safe : Protected {x with jump := jump} τ A) :
    Confined g l := by
  obtain ⟨e,me,key⟩ := cross.inside
  obtain ⟨_,_,left⟩ := cross.pos.left
  obtain ⟨t,eq,lo,hi⟩ := cross.west
  apply confined safe me (tags _) (fun _ _ t => t) left.sub.subset
  intro v mv u mu off
  rw [eq] at mu
  have hit := hi u ((List.mem_append.mp mu).resolve_left off)
  rw [←key]
  exact ⟨min_lt_of_left_lt (lo v mv),lt_max_of_lt_right hit⟩

theorem Crossing.east_secure (cross : Crossing x g pool A item τ d l r)
    (tags : ∀ d, Tagged g (x.lane d) (jump d)) (safe : Protected {x with jump := jump} τ A) :
    Confined g r := by
  obtain ⟨e,me,key⟩ := cross.inside
  obtain ⟨_,_,right⟩ := cross.pos.right
  obtain ⟨t,eq,lo,hi⟩ := cross.east
  apply confined safe me (tags _) (fun _ _ t => t) right.sub.subset
  intro v mv u mu off
  rw [eq] at mu
  have hit := lo u ((List.mem_append.mp mu).resolve_right off)
  rw [←key]
  exact ⟨min_lt_of_right_lt hit,lt_max_of_lt_left (hi v mv)⟩

theorem Crossing.routed (cross : Crossing x g pool A item τ d l r)
    (bk : Backing x h phy pool item.query.sep) (tags : ∀ d, Tagged g (x.lane d) (jump d))
    (safe : Protected {x with jump := jump} τ A)
    (valid : ∀ a c, ∀ᶠ τ in levels, Feasible (ask l r a c item.query.z item.query.sep) τ) :
    ∃ a c, Solution g pool item (ask l r a c item.query.z item.query.sep) := by
  obtain ⟨i,first,left⟩ := cross.pos.left
  obtain ⟨j,last,right⟩ := cross.pos.right
  obtain ⟨v,mv,rfl⟩ := left.mem
  obtain ⟨u,mu,rfl⟩ := right.mem
  obtain ⟨s,rd,_⟩ := node_live (tags _) mv
  obtain ⟨t,rd',_⟩ := node_live (tags _) mu
  have different : ∀ v ∈ x.lane d, ∀ u ∈ x.lane (!d), v.node ≠ u.node := by
    intro v m u n eq
    have := bk.apart m n eq
    cases d <;> contradiction
  let F : Fence := ⟨v.node,u.node,s,t,different _ mv _ mu⟩
  have live : F.live g := ⟨rd,rd'⟩
  have sub := left.sub.subset
  have sub' := right.sub.subset
  obtain ⟨ls,w,stop⟩ := left
  obtain ⟨rs,e,start⟩ := right
  have west := tags d
  have east := tags (!d)
  rw [w] at west
  rw [e] at east
  obtain ⟨a,m⟩ := clip_left west (fun _ _ t => t) (F:=F) stop
    (fun _ k => different _ (sub k) _ mu) live (cross.west_secure tags safe)
  obtain ⟨c,n⟩ := clip_right east (fun _ _ t => t) (F:=F) start
    (fun _ k => (different _ mv _ (sub' k)).symm) live (cross.east_secure tags safe)
  exact ⟨a,c,rfl,rfl,
    seat live (cross.shape F first last) stop start m n cross.divider
      (fun _ k _ k' => different _ (sub k) _ (sub' k'))
      (fun _ k => bk.off (sub k)) (fun _ k => bk.off (sub' k))
      (fun _ k => bk.points _ _ (sub k)) (fun _ k => bk.points _ _ (sub' k))
      cross.active (valid a c)⟩


theorem solve_indexed (bk : Backing x h phy pool item.query.sep)
    (tags : ∀ d, Tagged g (x.lane d) (jump d))
    (A : PerturbCmp.Params → Inputs)
    (input : ∃ base, Schedule.Valid base pool [] item)
    (valid : ∀ᶠ τ in levels, (∀ d, ChainAt (x.lane d) τ ((A τ).side d).toFinset) ∧
      NoThreeCollinear (A τ).points ∧ Protected {x with jump := jump} τ (A τ) ∧
      Located x item τ ∧ ∃ d l r, Crossing x g pool (A τ) item τ d l r) :
    ∃ q, Solution g pool item q ∧ contacts (retarget item q) = contacts item ∧
      ∀ᶠ τ in levels, Located x (retarget item q) τ := by
  obtain ⟨τ,_,_,safe,_,d,l,r,cross⟩ := valid.exists
  have ok : ∀ᶠ t in levels, (∀ k, ChainAt (x.lane k) t ((A t).side k).toFinset) ∧
      Crossing x g pool (A t) item t d l r := by
    filter_upwards [valid] with t prop
    obtain ⟨chain,_,_,_,d',l',r',cross'⟩ := prop
    obtain ⟨rfl,rfl,rfl⟩ := Position.unique bk cross.pos cross'.pos
    exact ⟨chain,cross'⟩
  obtain ⟨a,c,sol⟩ := cross.routed bk tags safe
    (fun _ _ => ok.mono (fun _ step => step.2.feasible step.1))
  refine ⟨_,sol,?_,?_⟩
  · obtain ⟨_,init⟩ := input
    obtain ⟨_,next⟩ := sol.2.2.1
    obtain ⟨t,⟨chain,three,_,where_,_⟩,⟨ans,old⟩,ans',new_⟩ :=
      (valid.and ((Ticket.solved init).and (Ticket.solved next))).exists
    obtain ⟨d',l',r',b,e,pos,eq,lo,hi⟩ := where_
    obtain ⟨rfl,rfl,rfl⟩ := Position.unique bk cross.pos pos
    obtain ⟨_,_,left⟩ := cross.pos.left
    obtain ⟨_,_,right⟩ := cross.pos.right
    refine same_contacts (a':=a) (c':=c) old new_ eq rfl (piece (chain _) left.sub)
      (piece (chain _) right.sub) ?_ ?_ lo hi ?_
    · obtain ⟨_,_,k⟩ := left;intro f;rw [f] at k;contradiction
    · obtain ⟨_,_,k⟩ := right;intro f;rw [f] at k;contradiction
    have sub : (vals l t).toFinset ∪ (vals r t).toFinset ⊆ (A t).points :=
      (Finset.union_subset_union (Ticket.vals_sub (chain _) left.sub)
        (Ticket.vals_sub (chain _) right.sub)).trans (by rw [Ticket.sides])
    exact fun X p m q n r u => three X p (sub m) q (sub n) r (sub u)
  filter_upwards [ok] with t step
  exact ⟨d,l,r,a,c,⟨cross.pos.left,cross.pos.right⟩,rfl,step.2.west.choose_spec.west,
    step.2.east.choose_spec.east⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge

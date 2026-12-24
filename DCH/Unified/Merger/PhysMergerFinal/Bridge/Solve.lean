module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Crossing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Filter MergerBands
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)

open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {h : Heap} {i j : ℕ} {d : Bool} {τ : PerturbCmp.Params}
open Set
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreBack LocalSearch
open MergerReplace.Search (model atAddr)
variable {A : Inputs} {g : Heap} {e : Point} {vs rest l r : List Loc}
  {F : Fence} {links : Links} {v : Loc} {y : Word}

open SymbolicBridgeSearch
open MergerReplace.Search (node)
open GuardWindowBridge Schedule
variable {S T : Finset Point} {L R : List Loc} {a c : Links} {Z : SymSep}

variable {x : Data} {pool : Finset Point} {item : Event} {u : Loc} {d' : Bool}

def Solution (g : Heap) (pool : Finset Point) (item : Event) (q : Update.Query) :=
  q.z = item.query.z ∧ q.sep = item.query.sep ∧
  (∃ base, Schedule.Valid base pool [] (retarget item q)) ∧ Nonempty (Clipped g (retarget item q))

theorem Crossing.solve (cross : Crossing x g pool A item τ d l r)
    (bk : Backing x h g pool item.query.sep) (safe : Protected x τ A)
    (valid : ∀ a c, ∀ᶠ τ in levels, Feasible (ask l r a c item.query.z item.query.sep) τ) :
    ∃ a c, Solution g pool item (ask l r a c item.query.z item.query.sep) := by
  obtain ⟨i,first,left⟩ := cross.pos.left
  obtain ⟨j,last,right⟩ := cross.pos.right
  obtain ⟨v,mv,rfl⟩ := left.mem
  obtain ⟨u,mu,rfl⟩ := right.mem
  obtain ⟨s,rd,_⟩ := node_live (bk.rows _) mv
  obtain ⟨t,rd',_⟩ := node_live (bk.rows _) mu
  have different : ∀ v ∈ x.lane d, ∀ u ∈ x.lane (!d), v.node ≠ u.node := by
    intro v m u n eq
    have := bk.apart m n eq
    cases d <;> contradiction
  let F : Fence := ⟨v.node,u.node,s,t,different _ mv _ mu⟩
  have live : F.live g := ⟨bk.inc _ _ rd,bk.inc _ _ rd'⟩
  have sub := left.sub.subset
  have sub' := right.sub.subset
  obtain ⟨ls,w,stop⟩ := left
  obtain ⟨rs,e,start⟩ := right
  have west := bk.rows d
  have east := bk.rows (!d)
  rw [w] at west
  rw [e] at east
  obtain ⟨a,m⟩ := clip_left west bk.inc (F:=F) stop
    (fun _ k => different _ (sub k) _ mu) live (cross.west_safe bk safe)
  obtain ⟨c,n⟩ := clip_right east bk.inc (F:=F) start
    (fun _ k => (different _ mv _ (sub' k)).symm) live (cross.east_safe bk safe)
  exact ⟨a,c,rfl,rfl,
    seat live (cross.shape F first last) stop start m n cross.divider
      (fun _ k _ k' => different _ (sub k) _ (sub' k'))
      (fun _ k => bk.off (sub k)) (fun _ k => bk.off (sub' k))
      (fun _ k => bk.points _ _ (sub k)) (fun _ k => bk.points _ _ (sub' k))
      cross.active (valid a c)⟩

def Located (x : Data) (item : Event) (τ : PerturbCmp.Params) :=
  ∃ d l r a c, Position x item d l r ∧
    item.query = ask l r a c item.query.z item.query.sep ∧
    (∀ v ∈ l, (v.eval τ).1 < item.query.z.evalX τ) ∧
    (∀ v ∈ r, item.query.z.evalX τ < (v.eval τ).1)

theorem solve (bk : Backing x h g pool item.query.sep)
    (A : PerturbCmp.Params → Inputs)
    (valid : ∀ᶠ τ in levels, (∀ d, ChainAt (x.lane d) τ ((A τ).side d).toFinset) ∧
      Protected x τ (A τ) ∧ ∃ d l r, Crossing x g pool (A τ) item τ d l r) :
    ∃ q, Solution g pool item q ∧ ∀ᶠ τ in levels, Located x (retarget item q) τ := by
  obtain ⟨τ,_,safe,d,l,r,cross⟩ := valid.exists
  have ok : ∀ᶠ t in levels, (∀ k, ChainAt (x.lane k) t ((A t).side k).toFinset) ∧
      Crossing x g pool (A t) item t d l r := by
    filter_upwards [valid] with t prop
    obtain ⟨chain,_,d',l',r',cross'⟩ := prop
    obtain ⟨rfl,rfl,rfl⟩ := Position.unique bk cross.pos cross'.pos
    exact ⟨chain,cross'⟩
  obtain ⟨a,c,sol⟩ := cross.solve bk safe
    (fun _ _ => ok.mono (fun _ step => step.2.feasible step.1))
  refine ⟨_,sol,?_⟩
  filter_upwards [ok] with t step
  exact ⟨d,l,r,a,c,⟨cross.pos.left,cross.pos.right⟩,rfl,step.2.west.choose_spec.west,
    step.2.east.choose_spec.east⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge

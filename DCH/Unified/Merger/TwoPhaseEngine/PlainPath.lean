module
public import DCH.Unified.Merger.TwoPhaseEngine.WingShoot
public import DCH.Unified.Merger.TwoPhaseEngine.WingLaunch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


open ColumnRay Set DisjointCoreCreate.Bridge
namespace Wing

variable {x : Data} {h : Heap} {d : Bool} {l r : Loc} {U : Finset Point}

theorem plain_hop (live : Direct.Live x h d) (empty : x.cuts d = [])
    (pair : Consecutive (x.lane d) l r) :
    Hop h true l r ∧ Hop h false r l := by
  have clear (v) (m : v ∈ x.lane d) : v.shortcut = none := by
    cases e : v.shortcut with
    | none => rfl
    | some j =>
      obtain ⟨c,mc,_⟩ := live.owner v m j e
      simp [empty] at mc
  obtain ⟨ml,mr⟩ := pair.mem
  obtain ⟨pre,post,eq⟩ := pair
  obtain ⟨a,ra,next,lc,_,ls,_⟩ := live.row eq
  obtain ⟨b,rb,_,rc,prev,rs,_⟩ := live.row
    (xs:=pre++[l]) (ys:=post) (v:=r) (by simpa using eq)
  rw [clear _ ml] at ls
  rw [clear _ mr] at rs
  have back : b 3 = .ptr l.addr := by
    simp [prev,Direct.last,DCH.Unified.JoinDelete.optPtr]
  exact ⟨⟨_,_,_,_,live.cache l ml,rfl,ra,next,rb,.inl ⟨rs,rc⟩⟩,
    ⟨_,_,_,_,live.cache r mr,rfl,rb,back,ra,.inl ⟨ls,lc⟩⟩⟩

theorem plain_chain (T : Finset Point) : ClippedChain T ∅ = upperVertices T := by
  simp [ClippedChain,clippedRegion,upperVertices]

theorem plain_path (live : Direct.Live x h d) (empty : x.cuts d = [])
    (chain : (x.lane d).map (Loc.eval τ) = UpperChain U) (fallback : Loc) :
    ∃ loc, (∀ p ∈ x.lane d, loc (p.eval τ) = p) ∧
      (∀ a ∈ ClippedChain U ∅, loc a ∈ x.lane d) ∧ ∀ east, Path east U ∅ τ h loc := by
  have nd : ((x.lane d).map (Loc.eval τ)).Nodup := by
    rw [chain];exact (upperChain_increasing _).imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  let loc (z : Point) := if m : ∃ p ∈ x.lane d, p.eval τ = z then m.choose else fallback
  have inv (p) (m : p ∈ x.lane d) : loc (p.eval τ) = p := by
    have yes : ∃ q ∈ x.lane d, q.eval τ = p.eval τ := ⟨_,m,rfl⟩
    rw [show loc (p.eval τ) = yes.choose from dite_eq_left yes]
    exact List.inj_on_of_nodup_map nd yes.choose_spec.1 m yes.choose_spec.2
  have info (a) (ma : a ∈ ClippedChain U ∅) : loc a ∈ x.lane d ∧ (loc a).eval τ = a := by
    rw [plain_chain,←mem_upperChain,←chain] at ma
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp ma
    rw [inv _ mp];exact ⟨mp,rfl⟩
  refine ⟨loc,inv,fun z m => (info z m).1,fun east =>
    ⟨fun z m => (info z m).2,fun z m => ⟨_,live.cache _ (info z m).1,rfl,rfl,rfl⟩,?_⟩⟩
  intro a b arc
  unfold Arc at arc
  rw [plain_chain] at arc
  obtain ⟨l,r,pair,la,rb⟩ := from_adjacent chain arc
  have hl := inv l pair.mem.1
  have hr := inv r pair.mem.2
  rw [la] at hl
  rw [rb] at hr
  cases east <;> simp only [left,right,Bool.false_eq_true,↓reduceIte] at hl hr
  · rw [hl,hr];exact (plain_hop live empty pair).2
  rw [hl,hr];exact (plain_hop live empty pair).1

end Wing

end DCH.Unified.Merger.TwoPhaseEngine

module
public import DCH.Unified.Merger.DisjointCoreBack.Projection
public import DCH.Unified.Merger.DisjointCoreFront.Edit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreFront PerturbCmp Filter
open TieBookWrapper (winner delivered)
open DisjointCoreCreate

variable {I J : Inputs} {p : Point} {K G : Finset Point} {side flip : Bool} {L : List Point}
  {x : Data} {u u' : Point → ℕ} {t : Params}

theorem ordinaryEdit (e : PerturbedEdit I K side p L J G flip) :
    LegalReplace I side p L ∧ I.replace side p L = J := by
  cases e with
  | replace _ _ edit => exact ⟨edit,rfl⟩
  | flip legal _ vis l r =>
    have same (xs : List Point) : splice p [p] xs = xs := by
      induction xs with
      | nil => rfl
      | cons y ys ih => by_cases h : y = p <;> simp [splice,h,ih]
    have fixed : I.replace side p [p] = I := by
      cases side <;> simp [Inputs.replace,Inputs.write,Inputs.side,same]
    exact ⟨⟨by cases side;exact l;exact r,vis,fixed.symm ▸ legal,by rw [fixed]⟩,fixed⟩

theorem publicSplice (e : PerturbedEdit I K side p L J G flip) {l r : List Point}
    (old : I.visible = l ++ p::r) : J.visible = l ++ delivered I J p ++ r := by
  obtain ⟨edit,rfl⟩ := ordinaryEdit e
  unfold delivered
  split
  · next m =>
    rw [(edit.retained_coordinate m).2.1,old];simp
  next gone =>
    exact DCH.JoinDelete.chain_splice gone edit.union_shrinks
      (fun _ ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) old

structure RimRows (I J : Inputs) (p : Point) (u u' : Point → ℕ) (x : Data) : Prop where
  splice : ∃ (a b c d f g : Loc) (l m r : List Loc) (pre post : List Point),
    I.visible = pre ++ p::post ∧ x.hull = [a,b,c] ++ (l++m++r) ++ [d,f,g] ∧ d.base = none ∧
    l.map Loc.addr = pre.map u ∧ r.map Loc.addr = post.map u ∧
    l.map Loc.addr = pre.map u' ∧ r.map Loc.addr = post.map u' ∧
    m.map Loc.addr = (delivered I J p).map u'

theorem RimRows.order (a : RimRows I J p u u' x) (e : PerturbedEdit I K side p L J G flip) :
    PublicOrder x.hull J u' ∧ ∀ q ∈ I.visible, q ≠ p → u' q = u q := by
  obtain ⟨a,b,c,d,f,g,l,m,r,pre,post,old,shape,nil,lp,rp,ln,rn,mn⟩ := a.splice
  constructor
  · refine ⟨a,b,c,d,f,g,nil,by rw [shape];simp,?_⟩
    simp only [ids,shape,List.map_append,ln,rn,mn,publicSplice e old];rfl
  intro q h ne
  rw [old,List.mem_append,List.mem_cons] at h
  rcases h with left|eq|right
  · exact List.map_inj_left.mp (ln.symm.trans lp) _ left
  · contradiction
  exact List.map_inj_left.mp (rn.symm.trans rp) _ right

structure Arcs (x : Data) (I J : Inputs) (K G : Finset Point) (p : Point) (t : Params) : Prop where
  partition : ∃ l m r : List Loc, x.hull = l ++ m ++ r ∧
    (painted t I K).visible = l.map (Loc.eval t) ++ winner t I K p :: r.map (Loc.eval t) ∧
    m.map (Loc.eval t) = (delivered I J p).map (winner t J G)

theorem absent {A B : Inputs} {q : Point} {ys : List Point}
    (s : PosState.TicketStep A side q ys B) (gone : q ∉ ys) : q ∉ B.points := by
  have no := Tie.erased s.legal s.edit gone
  have m := s.edit.present
  have sep := Finset.disjoint_left.mp s.apart
  rw [← s.result]
  cases side
  · exact fun hit => (Finset.mem_union.mp hit).elim (fun a => no (List.mem_toFinset.mp a))
      (fun b => sep (List.mem_toFinset.mpr m) b)
  exact fun hit => (Finset.mem_union.mp hit).elim (fun a => sep a (List.mem_toFinset.mpr m))
    (fun b => no (List.mem_toFinset.mp b))

theorem rimSplice (e : PerturbedEdit I K side p L J G flip)
    (a : ∀ᶠ t in levels, Arcs x I J K G p t) :
    ∀ᶠ t in levels, ∃ l m n : List Loc, x.hull = l ++ m ++ n ∧
      (painted t J G).visible = l.map (Loc.eval t) ++ m.map (Loc.eval t) ++ n.map (Loc.eval t) := by
  filter_upwards [e.geometry,a] with t g arcs
  obtain ⟨l,m,r,eq,old,mid⟩ := arcs.partition
  obtain ⟨s,gone,_,fresh,_⟩ := g
  refine ⟨l,m,r,eq,?_⟩
  rw [mid,← fresh,← s.result]
  exact DCH.JoinDelete.chain_splice (s.result.symm ▸ absent s gone) s.edit.union_shrinks
    (fun _ ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) old

end DCH.Unified.Merger.DisjointCoreBack

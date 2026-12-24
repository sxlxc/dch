module

public import DCH.Merger.RunMultiplicity
public import DCH.GeneralPosition
import Mathlib.Tactic

/-! # Initializing the search on the two sides of a crossing

Each fixed subchain consists of the original strict vertices on one side
of the event, up to the specified facing neighbor. This list realizes the
neighbor interface. A mixed edge spanning the event supplies true contacts
on the restricted chains, and general position identifies the returned
contacts with the full edge.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

def cutVertices (S : Finset Point) (keep : Point → Bool) := (UpperChain S).filter keep

theorem cut_chain (S : Finset Point) (keep : Point → Bool) :
    BaseChain (cutVertices S keep).toFinset (cutVertices S keep) := by
  let L := cutVertices S keep
  have sub : (↑L.toFinset : Set Point) ⊆ ↑S := by
    intro p hp
    exact upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp (List.mem_toFinset.mp hp)).1)
  refine ⟨(upperChain_increasing S).filter keep,fun q => ⟨fun hq => ?_,fun hq => ?_⟩,by simp⟩
  · exact upperVertex_persists (upperClosure_mono sub) (mem_upperChain.mp (List.mem_filter.mp hq).1)
      (List.mem_toFinset.mpr hq)
  · exact List.mem_toFinset.mp (upperVertices_subset _ hq)

def BaseChain.search {S : Finset Point} {L : List Point} (h : BaseChain S L) : SearchChain S where
  length := L.length
  node i := links (L.take i) (L[i]?.getD (0,0)) (L.drop (i+1))
  valid i hi := by
    have shape : L.take i ++ L[i] :: L.drop (i+1) = L := by
      rw [←List.drop_eq_getElem_cons hi,List.take_append_drop]
    simp only [List.getElem?_eq_getElem hi,Option.getD_some]
    apply links_valid
    rwa [shape]
  ordered i hi j hj := by
    simp only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some,links]
    refine ⟨List.pairwise_iff_getElem.mp h.increasing _ _ hi hj,fun lt => ?_⟩
    rcases lt_trichotomy i j with yes | eq | no
    · exact yes
    · exact (lt.ne (by subst j; rfl)).elim
    · exact (lt.asymm (List.pairwise_iff_getElem.mp h.increasing _ _ hj hi no)).elim
  all p hp := by
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ((h.vertices _).mpr hp)
    exact ⟨i,hi,by simp [links,hi,eq]⟩

theorem BridgeContacts.eq_of_noThree {U V S : Finset Point} {l r a b : Point} {t u : ℝ}
    (h : BridgeContacts U V l r t) (k : BridgeContacts U V a b u) (sep : Separated U V)
    (sub : U ∪ V ⊆ S) (triples : NoThreeCollinear S) : a=l ∧ b=r := by
  obtain rfl := separated_bridge_unique_slope sep h k
  have eqL := (h.left a k.mem_left).antisymm (k.left l h.mem_left)
  have eqR := (h.right b k.mem_right).antisymm (k.right r h.mem_right)
  let line : Point := (t,dual l t)
  have onLine {p : Point} (eq : dual l t = dual p t) : OnLine line p := by
    unfold OnLine line dual at *
    linarith
  have ls := sub (Finset.mem_union_left V h.mem_left)
  have rs := sub (Finset.mem_union_right U h.mem_right)
  have split (x) (hx : x ∈ U) (y) (hy : y ∈ V) : x ≠ y :=
    fun eq => (sep x hx y hy).ne (congrArg Prod.fst eq)
  constructor
  · rcases triples line l ls r rs a (sub (Finset.mem_union_left V k.mem_left))
      (onLine rfl) (onLine h.meet) (onLine eqL) with same | same | same
    · exact (split _ h.mem_left _ h.mem_right same).elim
    · exact same.symm
    · exact (split _ k.mem_left _ h.mem_right same.symm).elim
  · rcases triples line l ls r rs b (sub (Finset.mem_union_right U k.mem_right))
      (onLine rfl) (onLine h.meet) (onLine (h.meet.trans eqR)) with same | same | same
    · exact (split _ h.mem_left _ h.mem_right same).elim
    · exact (split _ h.mem_left _ k.mem_right same).elim
    · exact same.symm

/-- Start at a left outside neighbor and a right outside neighbor whose
columns enclose the event. The true contacts can lie arbitrarily far away.
A supplied table may jump over them during the search. -/
theorem event_search {S T : Finset Point} {a b l r : Point}
    (av : a ∈ upperVertices S) (bv : b ∈ upperVertices T) (apart : a.1 < b.1)
    (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r) (ls : l ∈ S) (rt : r ∈ T)
    (enclL : l.1 ≤ a.1) (enclR : b.1 ≤ r.1) (jumps : Bypasses) :
    ∃ s : ExecutedSearch, s.jumps = jumps ∧ s.finish = (l,r) ∧
      ((s.A.node s.start.left.atIndex).point,(s.B.node s.start.right.atIndex).point) = (a,b) ∧
      (NoThreeCollinear (S ∪ T : Finset Point) →
        ((s.A.node s.result.final.left.atIndex).point,(s.B.node s.result.final.right.atIndex).point) = (l,r)) := by
  let L := cutVertices S (fun p => decide (p.1 ≤ a.1))
  let R := cutVertices T (fun p => decide (b.1 ≤ p.1))
  let U := L.toFinset
  let V := R.toFinset
  let A := (cut_chain S (fun p => decide (p.1 ≤ a.1))).search
  let B := (cut_chain T (fun p => decide (b.1 ≤ p.1))).search
  have inL (p : Point) : p ∈ U ↔ p ∈ upperVertices S ∧ p.1 ≤ a.1 := by
    simp [U,L,cutVertices,mem_upperChain]
  have inR (p : Point) : p ∈ V ↔ p ∈ upperVertices T ∧ b.1 ≤ p.1 := by
    simp [V,R,cutVertices,mem_upperChain]
  have subS : S ⊆ S ∪ T := Finset.subset_union_left
  have subT : T ⊆ S ∪ T := Finset.subset_union_right
  have lv := upperVertex_persists (upperClosure_mono (show (S : Set Point) ⊆ ↑(S ∪ T : Finset Point) from subS)) edge.1 ls
  have rv := upperVertex_persists (upperClosure_mono (show (T : Set Point) ⊆ ↑(S ∪ T : Finset Point) from subT)) edge.2.1 rt
  have getL (p) (hp : p ∈ U) := A.all p (((cut_chain S _).vertices _).mp (List.mem_toFinset.mp hp))
  have getR (p) (hp : p ∈ V) := B.all p (((cut_chain T _).vertices _).mp (List.mem_toFinset.mp hp))
  obtain ⟨i,hi,ei⟩ := getL a ((inL a).mpr ⟨av,le_rfl⟩)
  obtain ⟨j,hj,ej⟩ := getR b ((inR b).mpr ⟨bv,le_rfl⟩)
  obtain ⟨g,hg,eg⟩ := getL l ((inL l).mpr ⟨lv,enclL⟩)
  obtain ⟨k,hk,ek⟩ := getR r ((inR r).mpr ⟨rv,enclR⟩)
  let st : SearchPosition := ⟨⟨0,i,A.length⟩,⟨0,j,B.length⟩⟩
  have val : st.Valid A.length B.length g k := by simp [st,SearchPosition.Valid,Window.Inside,hi,hj,hg,hk]
  have face : st.Facing g k := by
    exact ⟨le_of_not_gt (fun lt => enclL.not_gt (by simpa only [ei,eg] using (A.ordered i hi g hg).mp lt)),
      le_of_not_gt (fun lt => enclR.not_gt (by simpa only [ek,ej] using (B.ordered k hk j hj).mp lt))⟩
  obtain ⟨z,az,zb⟩ := exists_between apart
  have left (p) (hp : p ∈ U) := ((inL p).mp hp).2.trans_lt az
  have right (p) (hp : p ∈ V) := zb.trans_le ((inR p).mp hp).2
  let t := edgeSlope l r
  have same : dual l t = dual r t := dual_eq_slope edge.2.2.1
  have sup (p : Point) (hp : p ∈ S ∪ T) : dual l t ≤ dual p t :=
    (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge _ (subset_upperClosure _ hp))
  have subset : U ∪ V ⊆ S ∪ T := Finset.union_subset_union
    (fun p hp => upperVertices_subset _ ((inL p).mp hp).1) (fun p hp => upperVertices_subset _ ((inR p).mp hp).1)
  have goal : BridgeContacts U V l r t := ⟨(inL l).mpr ⟨lv,enclL⟩,(inR r).mpr ⟨rv,enclR⟩,same,
    fun p hp => sup p (subset (Finset.mem_union_left V hp)),
    fun p hp => same ▸ sup p (subset (Finset.mem_union_right U hp))⟩
  let s : ExecutedSearch := ⟨U,V,A,B,z,left,right,jumps,g,k,t,eg ▸ ek ▸ goal,st,val,face⟩
  refine ⟨s,rfl,Prod.ext eg ek,Prod.ext ei ej,fun triples => ?_⟩
  obtain ⟨ea,eb⟩ := goal.eq_of_noThree s.result_spec.2.contact
    (fun p hp q hq => (left p hp).trans (right q hq)) subset triples
  exact Prod.ext ea eb

end DCH.Merger

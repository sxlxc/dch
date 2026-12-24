module

public import DCH.Merger.Machine.BridgeEntry
public import DCH.Merger.ReportedBridge

/-! Bind the native search to the ordered prefix and suffix at an
identified equality. Its divider is their arithmetic midpoint, its
first candidates are the two facing endpoints, and its returned
contacts form the global union edge above the event. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open scoped Classical
open Set

def facing (m n : ℕ) : SearchPosition := ⟨⟨0,m-1,m⟩,⟨0,0,n⟩⟩

structure Plan {U V : Finset Point} (A : SearchChain U) (B : SearchChain V) (z : ℝ) where
  left : ∀ p∈U,p.1<z
  right : ∀ p∈V,z<p.1
  gi : ℕ
  gj : ℕ
  t : ℝ
  goal : BridgeContacts U V (A.node gi).point (B.node gj).point t
  valid : (facing A.length B.length).Valid A.length B.length gi gj
  toward : (facing A.length B.length).Facing gi gj

def Plan.execution {U V : Finset Point} {A : SearchChain U} {B : SearchChain V} {z} (p : Plan A B z) (jumps : Bypasses) : ExecutedSearch :=
  ⟨U,V,A,B,z,p.left,p.right,jumps,p.gi,p.gj,p.t,p.goal,facing A.length B.length,p.valid,p.toward⟩

def cutL (S : Finset Point) (a : Point) := cutVertices S (fun p => decide (p.1≤a.1))
def cutR (T : Finset Point) (b : Point) := cutVertices T (fun p => decide (b.1≤p.1))
def chainL (S : Finset Point) (a : Point) : SearchChain (cutL S a).toFinset := (cut_chain S (fun p => decide (p.1≤a.1))).search
def chainR (T : Finset Point) (b : Point) : SearchChain (cutR T b).toFinset := (cut_chain T (fun p => decide (b.1≤p.1))).search

theorem event_plan {S T : Finset Point} {a b l r : Point} (av : a∈upperVertices S) (bv : b∈upperVertices T)
    (apart : a.1<b.1) (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r) (ls : l∈S) (rt : r∈T)
    (enclL : l.1≤a.1) (enclR : b.1≤r.1) :
    ∃ p : Plan (chainL S a) (chainR T b) ((a.1+b.1)/2),
      ((chainL S a).node ((chainL S a).length-1)).point=a ∧ ((chainR T b).node 0).point=b ∧
      ∀ jumps,(p.execution jumps).finish=(l,r) ∧ (NoThreeCollinear (S∪T : Finset Point) →
        let e := p.execution jumps
        ((e.A.node e.result.final.left.atIndex).point,(e.B.node e.result.final.right.atIndex).point)=(l,r)) := by
  let U := (cutL S a).toFinset
  let V := (cutR T b).toFinset
  let A := chainL S a
  let B := chainR T b
  have inL (x : Point) : x∈U ↔ x∈upperVertices S ∧ x.1≤a.1 := by simp [U,cutL,cutVertices]
  have inR (x : Point) : x∈V ↔ x∈upperVertices T ∧ b.1≤x.1 := by simp [V,cutR,cutVertices]
  have subS : S⊆S∪T := Finset.subset_union_left
  have subT : T⊆S∪T := Finset.subset_union_right
  have lv := upperVertex_persists (upperClosure_mono (show (S : Set Point) ⊆ ↑(S∪T : Finset Point) from subS)) edge.1 ls
  have rv := upperVertex_persists (upperClosure_mono (show (T : Set Point) ⊆ ↑(S∪T : Finset Point) from subT)) edge.2.1 rt
  have getL (x) (hx : x∈U) := A.all x (((cut_chain S _).vertices _).mp (List.mem_toFinset.mp hx))
  have getR (x) (hx : x∈V) := B.all x (((cut_chain T _).vertices _).mp (List.mem_toFinset.mp hx))
  obtain ⟨i,hi,ia⟩ := getL _ ((inL _).mpr ⟨av,le_rfl⟩)
  obtain ⟨j,hj,jb⟩ := getR _ ((inR _).mpr ⟨bv,le_rfl⟩)
  obtain ⟨g,hg,ga⟩ := getL _ ((inL _).mpr ⟨lv,enclL⟩)
  obtain ⟨k,hk,kb⟩ := getR _ ((inR _).mpr ⟨rv,enclR⟩)
  have tipL : A.length-1 < A.length := by omega
  have tipR : 0 < B.length := by omega
  have faceL : i=A.length-1 := by
    by_contra ne
    have bad := (A.ordered _ hi _ tipL).mp (by omega : i<A.length-1)
    rw [ia] at bad
    exact bad.not_ge ((inL _).mp (upperVertices_subset _ (A.valid _ tipL).vertex)).2
  have faceR : j=0 := by
    by_contra ne
    have bad := (B.ordered _ tipR _ hj).mp (by omega : 0 < j)
    rw [jb] at bad
    exact bad.not_ge ((inR _).mp (upperVertices_subset _ (B.valid _ tipR).vertex)).2
  let z := (a.1+b.1)/2
  have left (x) (hx : x∈U) : x.1<z := by have := ((inL _).mp hx).2;dsimp [z];linarith
  have right (x) (hx : x∈V) : z<x.1 := by have := ((inR _).mp hx).2;dsimp [z];linarith
  let slope := edgeSlope l r
  have same : dual l slope=dual r slope := dual_eq_slope edge.2.2.1
  have sup (x : Point) (hx : x∈S∪T) : dual l slope ≤ dual x slope :=
    (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge _ (subset_upperClosure _ hx))
  have incl : U∪V ⊆ S∪T := Finset.union_subset_union
    (fun x hx => upperVertices_subset _ ((inL _).mp hx).1) (fun x hx => upperVertices_subset _ ((inR _).mp hx).1)
  have goal : BridgeContacts U V l r slope := ⟨(inL _).mpr ⟨lv,enclL⟩,(inR _).mpr ⟨rv,enclR⟩,same,
    fun x hx => sup x (incl (Finset.mem_union_left V hx)),fun x hx => same ▸ sup x (incl (Finset.mem_union_right U hx))⟩
  let p : Plan A B z := ⟨left,right,g,k,slope,ga ▸ kb ▸ goal,
    by simp [facing,SearchPosition.Valid,Window.Inside,hg,hk,tipL,tipR],
    by change g≤A.length-1 ∧ 0≤k;omega⟩
  refine ⟨p,faceL ▸ ia,faceR ▸ jb,fun jumps => ⟨Prod.ext ga kb,?_⟩⟩
  intro triples
  let e := p.execution jumps
  obtain ⟨x,y⟩ := goal.eq_of_noThree e.result_spec.2.contact (fun x hx y hy => (left x hx).trans (right y hy)) incl triples
  exact Prod.ext x y

end DCH.Merger.Physical.BridgeCode

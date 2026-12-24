module

public import DCH.Merger.Machine.BridgeGapAtlas
public import DCH.Merger.Machine.BridgeSpliceTerminals

/-! Local characterization of the bridge archive for an arbitrary
interleaving of the two chains. A mixed edge owns two opposite
endpoint records. Consecutive edges sharing a vertex use different
records there. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture Overlay
open scoped Classical


def PublicArc (K : Inputs) (e : Point×Point) : Prop :=
  Adjacent (upperVertices K.points) e.1 e.2 ∧ Mixed K.left.toFinset K.right.toFinset e.1 e.2

def endpointOf (e : Point×Point) (f : Bool) : Point := if f then e.1 else e.2

theorem PublicArc.endpoint {K e} (m : PublicArc K e) (f : Bool) :
    endpointOf e f∈upperVertices K.points := by cases f;exact m.1.2.1;exact m.1.1

theorem endpoint_unique {S : Finset Point} {e k : Point×Point}
    (first : Adjacent (upperVertices S) e.1 e.2) (second : Adjacent (upperVertices S) k.1 k.2)
    {f} (same : endpointOf e f=endpointOf k f) : e=k := by
  cases f
  · change e.2=k.2 at same
    exact event_edge_unique upperVertex_x_injective first second .leftRay (x:=e.2.1)
      ⟨first.2.2.1,le_rfl⟩ (by rw [same];exact ⟨second.2.2.1,le_rfl⟩)
  · change e.1=k.1 at same
    exact event_edge_unique upperVertex_x_injective first second .rightRay (x:=e.1.1)
      ⟨le_rfl,first.2.2.1⟩ (by rw [same];exact ⟨le_rfl,second.2.2.1⟩)

def ResidentPair (K : Inputs) (src : Bool→List Cell) (room : Point→Bool→ℕ) (h : Storage) (e : Point×Point) :=
  ∃g out inc,GapRows K src e g out inc ∧
    (out.atRow (room e.1 true)).Stored h ∧ (inc.atRow (room e.2 false)).Stored h

theorem ResidentPair.copy {K src room h k e} (pair : ResidentPair K src room h e)
    (rd : ∀f,∀i : Fin 9,i.val<3 →
      read k (room (endpointOf e f) f) i=read h (room (endpointOf e f) f) i) :
    ResidentPair K src room k e := by
  obtain ⟨g,out,inc,rows,l,r⟩ := pair
  exact ⟨g,out,inc,rows,⟨(rd true 0 (by decide)).trans l.edit,(rd true 1 (by decide)).trans l.keep,
    (rd true 2 (by decide)).trans l.target⟩,⟨(rd false 0 (by decide)).trans r.edit,(rd false 1 (by decide)).trans r.keep,
    (rd false 2 (by decide)).trans r.target⟩⟩

def Occupied (K : Inputs) (src : Bool→List Cell) (room : Point→Bool→ℕ) (h : Storage)
    (q : Point) (f : Bool) (a : Data) :=
  (a.atRow (room q f)).Stored h ∧
  (∃e,PublicArc K e ∧ q=endpointOf e f ∧ a.contact.point=endpointOf e (!f)) ∧
  ∀g,q∈K.side g →
    a.Valid (K.side g).toFinset (K.side (!g)).toFinset q f ∧
    a.facing∈src g ∧ a.other∈src (!g) ∧ a.contact∈src (!g)

theorem side_unique {K : Inputs} (ex : exclusive K) {a b q} (ma : q∈K.side a) (mb : q∈K.side b) : a=b := by
  cases a <;> cases b <;> first | rfl |
    exact (Finset.disjoint_left.mp ex (List.mem_toFinset.mpr ma) (List.mem_toFinset.mpr mb)).elim |
    exact (Finset.disjoint_left.mp ex (List.mem_toFinset.mpr mb) (List.mem_toFinset.mpr ma)).elim

theorem ResidentPair.occupied {K src room h e} (pair : ResidentPair K src room h e)
    (pts : ∀g,(src g).map Cell.point=K.side g) (ex : exclusive K) (arc : PublicArc K e) (f) :
    ∃a,Occupied K src room h (endpointOf e f) f a := by
  obtain ⟨g,out,inc,rows,l,r⟩ := pair
  have own {b c} (m : c∈src b) : c.point∈K.side b := pts b ▸ List.mem_map_of_mem m
  cases f
  · refine ⟨inc,r,⟨e,arc,rfl,rows.right⟩,?_⟩
    intro b mb
    have eq := side_unique ex mb (show e.2∈K.side (!g) from rows.left ▸ own rows.outgoingCells.2.2)
    rw [eq,Bool.not_not]
    exact ⟨rows.incoming,rows.incomingCells⟩
  · refine ⟨out,l,⟨e,arc,rfl,rows.left⟩,?_⟩
    intro b mb
    have eq := side_unique ex mb (show e.1∈K.side g from rows.right ▸ own rows.incomingCells.2.2)
    rw [eq]
    exact ⟨rows.outgoing,rows.outgoingCells⟩

theorem archive_of_pairs {K : Inputs} {src : Bool→List Cell} {h loc room}
    (pts : ∀g,(src g).map Cell.point=K.side g) (ex : exclusive K)
    (ports : ∀g,∀c∈src g,Room h loc room c.point)
    (back : ∀g,∀c∈src g,read h c.addr 2=some (.ptr (loc c.point)))
    (empty : ∀g,∀c∈src g,∀f,(∀e,PublicArc K e → c.point≠endpointOf e f) → read h (room c.point f) 0=some .nil)
    (pairs : ∀e,PublicArc K e → ResidentPair K src room h e) :
    ∃atlas : Atlas K src,atlas.Stored h loc room := by
  let index (q f) := if h : ∃a,Occupied K src room h q f a then some h.choose else none
  have own {b c} (m : c∈src b) : c.point∈K.side b := pts b ▸ List.mem_map_of_mem m
  have seen {q f a} (m : index q f=some a) : Occupied K src room h q f a := by
    unfold index at m
    split at m
    · rename_i prop_
      exact Option.some.inj m ▸ prop_.choose_spec
    · contradiction
  have find {q f e} (m : PublicArc K e) (eq : q=endpointOf e f) :
      ∃a∈index q f,a.contact.point=endpointOf e (!f) := by
    subst q
    have set := (pairs e m).occupied pts ex m f
    have hit : index (endpointOf e f) f=some set.choose := by simp only [index,dite_eq_left set]
    obtain ⟨b,arc,same,contact⟩ := (seen hit).2.1
    rw [←endpoint_unique m.1 arc.1 same] at contact
    exact ⟨_,hit,contact⟩
  have full : ∀g,∀c∈src g,∀f (q : Point),q∈(K.side (!g)).toFinset →
      (if f then Mixed K.left.toFinset K.right.toFinset c.point q else Mixed K.left.toFinset K.right.toFinset q c.point) →
      (if f then Adjacent (upperVertices K.points) c.point q else Adjacent (upperVertices K.points) q c.point) →
      ∃a∈index c.point f,a.contact.point=q := by
    intro g c _ f q _ mix adj
    cases f
    · exact find (e:=(q,c.point)) (f:=false) ⟨adj,mix⟩ rfl
    · exact find (e:=(c.point,q)) (f:=true) ⟨adj,mix⟩ rfl
  refine ⟨⟨index,fun g _ m _ _ hit => ((seen hit).2.2 g (own m)).1,
    fun g _ m _ _ hit => ((seen hit).2.2 g (own m)).2,full⟩,?_,back⟩
  intro g c m
  refine ⟨(ports g c m).first,(ports g c m).second,?_,fun _ _ hit => (seen hit).1⟩
  intro f no
  apply empty g c m f
  intro e arc eq
  obtain ⟨a,ma,_⟩ := find arc eq
  have bad : (none : Option Data)=some a := no.symm.trans ma
  contradiction

end DCH.Merger.Physical.PaperReplace

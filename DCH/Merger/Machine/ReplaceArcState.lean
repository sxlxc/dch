module

public import DCH.Merger.Machine.ReplaceResidentPairs
public import DCH.Merger.Machine.ReplaceEventRenewal

/-! Invariants of a bridge search pass. Every unchanged bridge has
usable contact pointers before its facing records are changed. A
completed pair remains valid through later changes, including a
change of the other slot on the same handle. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical


def ContactsAt (W : Context) (h : Storage) (g : Bool) (e : Point×Point) :=
  ∃x∈W.xs g,∃y∈W.xs (!g),x.point=e.1 ∧ y.point=e.2 ∧
    read h (W.room e.1 true) 2=some (.ptr y.addr) ∧ read h (W.room e.2 false) 2=some (.ptr x.addr)

structure ArcState (I K : Inputs) (W : Context) (h : Storage) : Prop where
  contacts : ∀e,PublicArc I e → PublicArc K e → ∀g,e.1∈(K.side g).toFinset →
    e.2∈(K.side (!g)).toFinset → ContactsAt W h g e
  vacant : ∀q∈K.points,∀f,(∀e,PublicArc K e → q≠endpointOf e f) → read h (W.room q f) 0=some .nil

structure ArcPass (I K : Inputs) (W : Context) (h k : Storage) : Prop where
  state : ArcState I K W k
  keep : ∀e,PublicArc K e → ResidentPair K W.xs W.room h e → ResidentPair K W.xs W.room k e

structure ArcLayout (K : Inputs) (W : Context) : Prop where
  separate : ∀q∈K.points,∀a∈K.points,∀f g,W.room q f=W.room a g → q=a ∧ f=g
  points : ∀g,(W.xs g).map Cell.point=K.side g
  exclusive_ : exclusive K

variable {I K : Inputs} {W : Context} {h k t : Storage} {e : Point×Point}

theorem ArcState.skip (v : ArcState I K W h) : ArcPass I K W h h := ⟨v,fun _ _ m => m⟩

theorem ArcPass.thenPass (first : ArcPass I K W h k) (last : ArcPass I K W k t) :
    ArcPass I K W h t := ⟨last.state,fun a ma pair => last.keep a ma (first.keep a ma pair)⟩

theorem ArcLayout.off (layout : ArcLayout K W) (cur : PublicArc K e)
    {q} (mq : q∈K.points) {f} (ne : q≠endpointOf e f) :
    W.room q f≠W.room e.1 true ∧ W.room q f≠W.room e.2 false := by
  have other (g) (eq : W.room q f=W.room (endpointOf e g) g) : False := by
    obtain ⟨eq,hf⟩ := layout.separate q mq _ (upperVertices_subset _ (cur.endpoint g)) _ _ eq
    exact ne (hf.symm ▸ eq)
  exact ⟨other true,other false⟩

theorem ArcLayout.contacts (layout : ArcLayout K W) (pair : ResidentPair K W.xs W.room k e)
    (g : Bool) (left : e.1∈(K.side g).toFinset) : ContactsAt W k g e := by
  obtain ⟨b,out,inc,rows,l,r⟩ := pair
  have side : inc.contact.point∈K.side b := layout.points b ▸ List.mem_map_of_mem rows.incomingCells.2.2
  have eq := side_unique layout.exclusive_ (List.mem_toFinset.mp left) (rows.right ▸ side)
  subst g
  exact ⟨inc.contact,rows.incomingCells.2.2,out.contact,rows.outgoingCells.2.2,rows.right,rows.left,l.target,r.target⟩

theorem ArcState.publish (v : ArcState I K W h) (layout : ArcLayout K W) (cur : PublicArc K e)
    (pair : ResidentPair K W.xs W.room k e)
    (away : ∀q∈K.points,∀f,q≠endpointOf e f → ∀j : Fin 9,j.val<3 →
      read k (W.room q f) j=read h (W.room q f) j) :
    ArcPass I K W h k := by
  have frame (a) (ma : PublicArc K a) (ne : a≠e) (f) :=
    away _ (upperVertices_subset _ (ma.endpoint f)) f (fun eq => ne (endpoint_unique ma.1 cur.1 eq))
  refine ⟨⟨?_,fun q mq f off => (away q mq f (off _ cur) 0 (by decide)).trans (v.vacant q mq f off)⟩,?_⟩
  · intro a old now g left right
    by_cases same : a=e
    · subst a;exact layout.contacts pair g left
    obtain ⟨x,mx,y,my,px,py,l,r⟩ := v.contacts a old now g left right
    exact ⟨x,mx,y,my,px,py,(frame a now same true 2 (by decide)).trans l,(frame a now same false 2 (by decide)).trans r⟩
  · intro a ma prev
    by_cases same : a=e
    · exact same.symm ▸ pair
    exact prev.copy (frame a ma same)

theorem sides_from_slots {g : Bool} {a b u v : Cell}
    (px : u.point=e.1) (py : v.point=e.2)
    (lo : (Data.mk a b v).Valid (K.side g).toFinset (K.side (!g)).toFinset e.1 true)
    (hi : (Data.mk b a u).Valid (K.side (!g)).toFinset (K.side g).toFinset e.2 false) :
    e.1∈(K.side g).toFinset ∧ e.2∈(K.side (!g)).toFinset :=
  ⟨px ▸ (show u.point∈(K.side g).toFinset from hi.contact),py ▸ (show v.point∈(K.side (!g)).toFinset from lo.contact)⟩

theorem ArcState.bind (v : ArcState I K W h) (layout : ArcLayout K W) (cur : PublicArc K e)
    {g a b hit j z rev} (write : CrossingRoute.Updated K h k W.loc W.room j z e g a b hit rev W.xs)
    (old : hit=false → PublicArc I e) (a₀ : a∈W.xs g) (b₀ : b∈W.xs (!g)) (avoid : ∀q f,W.room q f≠j) :
    ArcPass I K W h k ∧ ResidentPair K W.xs W.room k e := by
  have prev (skip : hit=false) : ContactsAt W h g e := by
    obtain ⟨_,_,px,py,lo,hi,_⟩ := write.slots
    obtain ⟨left,right⟩ := sides_from_slots px py lo hi
    exact v.contacts e (old skip) cur g left right
  obtain ⟨x,mx,y,my,px,py,lo,hi,l,r⟩ := write.resident prev
  have pair : ResidentPair K W.xs W.room k e :=
    ⟨g,⟨a,b,y⟩,⟨b,a,x⟩,⟨py,px,lo,hi,⟨a₀,b₀,my⟩,⟨b₀,a₀,mx⟩⟩,l,r⟩
  refine ⟨v.publish layout cur pair ?_,pair⟩
  intro q mq f off i mi
  have diff := layout.off cur mq off
  apply write.frame.2
  rintro (⟨eq,_⟩|⟨either,_⟩|⟨_,_,rfl⟩)
  · exact avoid _ _ eq
  · exact either.elim diff.1 diff.2
  · contradiction

end DCH.Merger.Physical.PaperReplace

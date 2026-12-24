module

public import DCH.Merger.Machine.ReplaceBatchPairs

/-! Precisely which incident bridge descriptors the purge can clear.
The old archive is complete in both directions and every nonempty
descriptor belongs to an actual mixed edge. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical


variable {I : Inputs} {e : Point×Point} {src : Bool→List Cell}

theorem PublicArc.survives {d p L} (arc : PublicArc I e) (legal : LegalReplace I d p L)
    (dis : exclusive (I.replace d p L)) (left : e.1≠p) (right : e.2≠p) :
    PublicArc (I.replace d p L) e := by
  let K := I.replace d p L
  have l := upperVertices_subset _ arc.1.1
  have r := upperVertices_subset _ arc.1.2.1
  refine ⟨adjacent_persists arc.1 legal.union_shrinks (retains_input l left) (retains_input r right),?_⟩
  have ls (g : Bool) : e.1∈(K.side g).toFinset ↔ e.1∈(I.side g).toFinset := by
    simpa using retainedSide (p:=p) l left dis g
  have rs (g : Bool) : e.2∈(K.side g).toFinset ↔ e.2∈(I.side g).toFinset := by
    simpa using retainedSide (p:=p) r right dis g
  change ((e.1∈(K.side false).toFinset ∧ e.1∉(K.side true).toFinset ∧ e.2∈(K.side true).toFinset ∧ e.2∉(K.side false).toFinset) ∨
    (e.1∈(K.side true).toFinset ∧ e.1∉(K.side false).toFinset ∧ e.2∈(K.side false).toFinset ∧ e.2∉(K.side true).toFinset))
  simp only [ls,rs];exact arc.2

theorem PublicArc.rows (arc : PublicArc I e) (atlas : Atlas I src) (pts : ∀g,(src g).map Cell.point=I.side g) :
    ∃g out inc,GapRows I src e g out inc ∧ atlas.data e.1 true=some out ∧ atlas.data e.2 false=some inc := by
  have sides : ∃g,e.1∈(I.side g).toFinset ∧ e.2∈(I.side (!g)).toFinset :=
    arc.2.elim (fun a => ⟨false,a.1,a.2.2.1⟩) (fun a => ⟨true,a.1,a.2.2.1⟩)
  obtain ⟨g,ls,rt⟩ := sides
  obtain ⟨x,mx,px⟩ := List.mem_map.mp ((pts g).symm ▸ List.mem_toFinset.mp ls)
  obtain ⟨y,my,py⟩ := List.mem_map.mp ((pts (!g)).symm ▸ List.mem_toFinset.mp rt)
  obtain ⟨out,mo,co⟩ := atlas.covers g x mx true e.2 rt (px ▸ arc.2) (px ▸ arc.1)
  obtain ⟨inc,mi,ci⟩ := atlas.covers (!g) y my false e.1 (by simpa using ls) (py ▸ arc.2) (py ▸ arc.1)
  have a := atlas.genuine g x mx true out mo
  have b := atlas.genuine (!g) y my false inc mi
  have c := atlas.members (!g) y my false inc mi
  rw [Bool.not_not] at b c
  exact ⟨g,out,inc,⟨co,ci,px ▸ a,py ▸ b,atlas.members g x mx true out mo,c⟩,px ▸ mo,py ▸ mi⟩

theorem sides_mixed (ex : exclusive I) {g a b} (l : a∈(I.side g).toFinset) (r : b∈(I.side (!g)).toFinset) :
    Mixed I.left.toFinset I.right.toFinset a b := by
  have dis : Disjoint (I.side g).toFinset (I.side (!g)).toFinset := by cases g;exact ex;exact ex.symm
  have left := Finset.disjoint_left.mp dis l
  have right := Finset.disjoint_left.mp dis.symm r
  cases g
  · exact .inl ⟨l,left,r,right⟩
  · exact .inr ⟨l,left,r,right⟩

theorem tagged_slot (atlas : Atlas I src) (pts : ∀g,(src g).map Cell.point=I.side g) (ex : exclusive I)
    {q f a} (m : q∈I.points) (hit : atlas.data q f=some a) :
    ∃e,PublicArc I e ∧ q=endpointOf e f ∧ a.contact.point=endpointOf e (!f) := by
  have mem : ∃g,q∈(I.side g).toFinset :=
    (Finset.mem_union.mp m).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨g,mg⟩ := mem
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp ((pts g).symm ▸ List.mem_toFinset.mp mg)
  have data := atlas.genuine g c mc f a hit
  cases f
  · have adj : Adjacent (upperVertices I.points) a.contact.point c.point := by
      rw [←side_union I g,Finset.union_comm];exact data.adjacent
    exact ⟨(a.contact.point,c.point),⟨adj,sides_mixed ex data.contact (by simpa using mg)⟩,rfl,rfl⟩
  · have adj : Adjacent (upperVertices I.points) c.point a.contact.point := by
      rw [←side_union I g];exact data.adjacent
    exact ⟨(c.point,a.contact.point),⟨adj,sides_mixed ex mg data.contact⟩,rfl,rfl⟩

theorem PublicArc.cut (arc : PublicArc I e) (atlas : Atlas I src) (pts : ∀g,(src g).map Cell.point=I.side g)
    (room : Point→Bool→ℕ) (f : Bool) :
    room (endpointOf e f) f∈touched (endpointOf e (!f)) room (atlas.data (endpointOf e (!f))) := by
  obtain ⟨_,_,_,rows,l,r⟩ := arc.rows atlas pts
  cases f
  · exact List.mem_append_right _ (by simp [endpointOf,l,Capture.addresses,rows.left])
  · exact List.mem_append_left _ (by simp [endpointOf,r,Capture.addresses,rows.right])

theorem PublicArc.uncut (arc : PublicArc I e) (atlas : Atlas I src) (pts : ∀g,(src g).map Cell.point=I.side g)
    (ex : exclusive I) (room : Point→Bool→ℕ)
    (inj : ∀q∈I.points,∀z∈I.points,∀f g,room q f=room z g → q=z ∧ f=g)
    {p} (mp : p∈I.points) (away : ∀g,endpointOf e g≠p) (f : Bool) :
    room (endpointOf e f) f∉touched p room (atlas.data p) := by
  have mq := upperVertices_subset _ (arc.endpoint f)
  have free (g) : room (endpointOf e f) f∉Capture.addresses g p room (atlas.data p g) := by
    intro hit
    cases tag : atlas.data p g with
    | none => simp [Capture.addresses,tag] at hit
    | some a =>
      simp only [Capture.addresses,tag,Option.map_some,Option.getD_some,List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with eq|eq
      · exact away f (inj _ mq p mp _ _ eq).1
      obtain ⟨b,prior,ep,contact⟩ := tagged_slot atlas pts ex mp tag
      rw [contact] at eq
      obtain ⟨same,face⟩ := inj _ mq _ (upperVertices_subset _ (prior.endpoint (!g))) _ _ eq
      subst f
      have equal := endpoint_unique arc.1 prior.1 same
      exact away g (equal ▸ ep.symm)
  exact fun hit => (List.mem_append.mp hit).elim (free false) (free true)

end DCH.Merger.Physical.PaperReplace

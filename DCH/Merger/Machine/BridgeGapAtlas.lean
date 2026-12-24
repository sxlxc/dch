module

public import DCH.Merger.Machine.BridgeGapOwners
public import DCH.Merger.Machine.BridgeOldContacts

/-! The single mixed edge of separated sources occupies exactly two
permanent slots. Both creation and replacement use this reconstruction
from the native writes and the null marks in the remaining slots. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

def pairData (e : Point×Point) (out inc : Data) (q : Point) (f : Bool) : Option Data :=
  if f then (if q=e.1 then some out else none) else (if q=e.2 then some inc else none)

structure GapRows (I : Inputs) (xs : Bool→List Cell) (e : Point×Point) (g : Bool) (out inc : Data) : Prop where
  left : out.contact.point=e.2
  right : inc.contact.point=e.1
  outgoing : out.Valid (I.side g).toFinset (I.side (!g)).toFinset e.1 true
  incoming : inc.Valid (I.side (!g)).toFinset (I.side g).toFinset e.2 false
  outgoingCells : out.facing∈xs g ∧ out.other∈xs (!g) ∧ out.contact∈xs (!g)
  incomingCells : inc.facing∈xs (!g) ∧ inc.other∈xs g ∧ inc.contact∈xs g

def GapRows.atlas {I xs e g out inc} (r : GapRows I xs e g out inc)
    (pts : ∀b,(xs b).map Cell.point=I.side b) (ok : I.Legal) (gp : GeneralPosition I.points)
    (ex : exclusive I) (gap : gapPartner I e) : Atlas I xs := by
  have side {p : Point} {b a : Bool} (m : p∈I.side b) (n : p∈I.side a) : b=a := by
    cases a <;> cases b <;> first | rfl | exact (Finset.disjoint_left.mp ex (List.mem_toFinset.mpr m) (List.mem_toFinset.mpr n)).elim |
      exact (Finset.disjoint_left.mp ex (List.mem_toFinset.mpr n) (List.mem_toFinset.mpr m)).elim
  have own {b c} (m : c∈xs b) : c.point∈I.side b := pts b ▸ List.mem_map_of_mem m
  have l : e.1∈I.side g := r.right ▸ own r.incomingCells.2.2
  have u : e.2∈I.side (!g) := r.left ▸ own r.outgoingCells.2.2
  have only {a b} (adj : Adjacent (upperVertices I.points) a b) (mix : Mixed I.left.toFinset I.right.toFinset a b) : (a,b)=e :=
    gap_partner_unique (gap_old_or_event ok gp ex adj mix (gap_no_events ok gp ex gap)) gap
  refine ⟨pairData e out inc,?_,?_,?_⟩
  · intro b c m f x hit
    cases f
    · simp [pairData] at hit
      obtain ⟨pt,rfl⟩ := hit
      have eq := side (own m) (pt ▸ u);rw [eq,pt,Bool.not_not];exact r.incoming
    · simp [pairData] at hit
      obtain ⟨pt,rfl⟩ := hit
      have eq := side (own m) (pt ▸ l);rw [eq,pt];exact r.outgoing
  · intro b c m f x hit
    cases f
    · simp [pairData] at hit
      obtain ⟨pt,rfl⟩ := hit
      have eq := side (own m) (pt ▸ u);rw [eq,Bool.not_not];exact r.incomingCells
    · simp [pairData] at hit
      obtain ⟨pt,rfl⟩ := hit
      have eq := side (own m) (pt ▸ l);rw [eq];exact r.outgoingCells
  · intro b c m f q mq mix adj
    cases f
    · obtain ⟨lpt,rpt⟩ := Prod.mk.inj (only adj mix : (q,c.point)=(e.1,e.2))
      exact ⟨inc,by simp [pairData,rpt],r.right.trans lpt.symm⟩
    · obtain ⟨lpt,rpt⟩ := Prod.mk.inj (only adj mix : (c.point,q)=(e.1,e.2))
      exact ⟨out,by simp [pairData,lpt],r.left.trans rpt.symm⟩

theorem GapRows.stored {I xs e g out inc} (r : GapRows I xs e g out inc)
    (pts : ∀b,(xs b).map Cell.point=I.side b) (ok : I.Legal) (gp : GeneralPosition I.points)
    (ex : exclusive I) (gap : gapPartner I e) {h loc room}
    (ports : ∀b,∀c∈xs b,Room h loc room c.point)
    (back : ∀b,∀c∈xs b,read h c.addr 2=some (.ptr (loc c.point)))
    (blank : ∀b,∀c∈xs b,∀f,c.point≠(if f then e.1 else e.2) → read h (room c.point f) 0=some .nil)
    (left : (out.atRow (room e.1 true)).Stored h) (right : (inc.atRow (room e.2 false)).Stored h) :
    (r.atlas pts ok gp ex gap).Stored h loc room := by
  refine ⟨?_,back⟩
  intro b c m;let owner := ports b c m
  refine ⟨owner.first,owner.second,?_,?_⟩
  · intro f no;change pairData e out inc c.point f=none at no
    cases f <;> exact blank b c m _ (by simpa [pairData] using no)
  · intro f x yes;change pairData e out inc c.point f=some x at yes
    cases f
    · simp [pairData] at yes;obtain ⟨eq,rfl⟩ := yes;rw [eq];exact right
    · simp [pairData] at yes;obtain ⟨eq,rfl⟩ := yes;rw [eq];exact left

def emptyAtlas {I : Inputs} (xs : Bool→List Cell) (none_ : ∀a b,¬(Adjacent (upperVertices I.points) a b ∧ Mixed I.left.toFinset I.right.toFinset a b)) :
    Atlas I xs :=
  ⟨fun _ _ => none,by simp,by simp,by intro g c m f q mq mix adj;cases f <;> exact (none_ _ _ ⟨adj,mix⟩).elim⟩

theorem noMixed_of_empty {I : Inputs} {g : Bool} (no : I.side g=[]) (a b : Point) :
    ¬(Adjacent (upperVertices I.points) a b ∧ Mixed I.left.toFinset I.right.toFinset a b) := by
  rintro ⟨_,h|h⟩ <;> cases g <;> simp_all [Inputs.side]

theorem emptyAtlas_stored {I xs none_ h loc room}
    (slots : ∀g,∀c∈xs g,Slots h (loc c.point) (room c.point) (fun _ => none))
    (back : ∀g,∀c∈xs g,read h c.addr 2=some (.ptr (loc c.point))) : (emptyAtlas (I:=I) xs none_).Stored h loc room :=
  ⟨slots,back⟩

end DCH.Merger.Physical.BridgeCode.Capture

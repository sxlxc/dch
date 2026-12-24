module

public import DCH.Merger.Machine.BridgeReface

/-! Contacts of surviving mixed edges are read from the two existing
endpoint slots. Only the public-to-private links and the opposite
contact fields must survive the intervening certificate edits. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

structure OldContacts (I : Inputs) (h : Storage) (loc : Point→ℕ) (room : Point→Bool→ℕ) (pivot : Point) : Prop where
  find : ∀ l r,Adjacent (upperVertices I.points) l r → Mixed I.left.toFinset I.right.toFinset l r →
    l≠pivot → r≠pivot → ∃ x y : Cell,x.point=l ∧ y.point=r ∧ Room h loc room l ∧ Room h loc room r ∧
      room l true≠room r false ∧ read h (room l true) 2=some (.ptr y.addr) ∧ read h (room r false) 2=some (.ptr x.addr)

theorem Atlas.old_contacts {I xs} (A : Atlas I xs) {h loc room} (stored : A.Stored h loc room)
    (points : ∀ g,(xs g).map Cell.point=I.side g) (pivot : Point)
    (apart : ∀ l∈I.visible,∀ r∈I.visible,room l true≠room r false) : OldContacts I h loc room pivot := by
  constructor
  intro l r adj mixed _ _
  obtain ⟨g,ls,rt⟩ : ∃ g : Bool,l∈I.side g ∧ r∈I.side (!g) := by
    rcases mixed with f|b
    · exact ⟨false,List.mem_toFinset.mp f.1,List.mem_toFinset.mp f.2.2.1⟩
    · exact ⟨true,List.mem_toFinset.mp b.1,List.mem_toFinset.mp b.2.2.1⟩
  obtain ⟨a,ma,la⟩ := List.mem_map.mp ((points g).symm ▸ ls)
  obtain ⟨b,mb,rb⟩ := List.mem_map.mp ((points (!g)).symm ▸ rt)
  subst l r
  obtain ⟨out,fo,oy⟩ := A.covers g a ma true b.point (List.mem_toFinset.mpr rt) mixed adj
  obtain ⟨inc,fi,ix⟩ := A.covers (!g) b mb false a.point (by simpa using List.mem_toFinset.mpr ls) mixed adj
  have ar := stored.slots g a ma
  have br := stored.slots (!g) b mb
  exact ⟨inc.contact,out.contact,ix,oy,ar.room rfl rfl,br.room rfl rfl,apart _ (mem_upperChain.mpr adj.1) _ (mem_upperChain.mpr adj.2.1),(ar.used true out fo).target,(br.used false inc fi).target⟩

theorem OldContacts.copy {I h loc room p} (old : OldContacts I h loc room p) {k : Storage}
    (public_ : ∀ x,x≠p → read k (loc x) 7=read h (loc x) 7)
    (next : ∀ x,x≠p → read k (room x true) 3=read h (room x true) 3)
    (field : ∀ x,x≠p → ∀ g,read k (room x g) 2=read h (room x g) 2)
    (live : ∀ x,x≠p → ∀ g,room x g∈h.keys → room x g∈k.keys) : OldContacts I k loc room p := by
  have mv (x) (hx : x≠p) (r : Room h loc room x) : Room k loc room x :=
    ⟨(public_ x hx).trans r.first,(next x hx).trans r.second,fun g => live x hx g (r.resident g)⟩
  constructor
  intro l r e m lp rp
  obtain ⟨a,b,pa,pb,sl,sr,ne,left,right⟩ := old.find l r e m lp rp
  exact ⟨a,b,pa,pb,mv l lp sl,mv r rp sr,ne,(field l lp true).trans left,(field r rp false).trans right⟩

end DCH.Merger.Physical.BridgeCode.Capture

module

public import DCH.Merger.Machine.ExclusiveFrame
public import DCH.Merger.Machine.PublishState

/-! During bridge rebinding the deleted pivot still owns its physical
shell, base and locator. The source table obtained by reclamation is
also valid while those three records remain allocated. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

theorem Retire.kept_none (h : Storage) (d : Bool) (a : ℕ) (old : Cell) :
    Retire.kept h d a old none=((h.erase old.addr).erase old.base).erase a := by
  apply Finmap.ext_lookup
  intro i
  by_cases ca : i=a
  · subst i;simp only [Retire.kept,Finmap.lookup_erase]
  by_cases cb : i=old.base
  · subst i;simp only [Retire.kept,Finmap.lookup_erase_ne ca,Finmap.lookup_erase]
  by_cases cc : i=old.addr
  · subst i;simp only [Retire.kept,Retire.clearSide,Finmap.lookup_erase_ne ca,Finmap.lookup_erase_ne cb,Finmap.lookup_erase]
  simp only [Retire.kept,Retire.clearSide,Finmap.lookup_erase_ne ca,Finmap.lookup_erase_ne cb,Finmap.lookup_erase_ne cc]
  unfold setField;split <;> simp [Finmap.lookup_insert_of_ne _ ca]

theorem kept_extends (h : Storage) (d : Bool) (a : ℕ) (old : Cell) : Extends (Retire.kept h d a old none) h := by
  rw [Retire.kept_none];intro i row lk
  by_cases ca : i=a
  · subst i;rw [Finmap.lookup_erase] at lk;contradiction
  by_cases cb : i=old.base
  · subst i;rw [Finmap.lookup_erase_ne ca,Finmap.lookup_erase] at lk;contradiction
  by_cases cc : i=old.addr
  · subst i;rw [Finmap.lookup_erase_ne ca,Finmap.lookup_erase_ne cb,Finmap.lookup_erase] at lk;contradiction
  simpa only [Finmap.lookup_erase_ne ca,Finmap.lookup_erase_ne cb,Finmap.lookup_erase_ne cc] using lk

theorem extended_base {h k : Storage} (ext : Extends h k) {q : Cell} (base : Base h q) : Base k q := by
  obtain ⟨row,live,x,y⟩ := base;exact ⟨row,ext _ _ live,x,y⟩

theorem extended_payload {h k : Storage} (ext : Extends h k) {q : Cell} (pay : HasPayload h q) : HasPayload k q :=
  ⟨Extends.read ext pay.1,extended_base ext pay.2⟩

theorem Staged.extends {m I dir l r A B loc seen k} (s : Staged m I dir l r A B loc seen) (ext : Extends m.heap k) :
    Staged ⟨m.regs,k⟩ I dir l r A B loc seen := by
  have data : Directory k dir (headers l r) := ⟨fun d => Extends.read ext (s.directory.header d),fun d => Extends.read ext (s.directory.parent d)⟩
  refine ⟨s.legal,⟨s.roots.current,data.header false,data.header true,s.roots.leftSource.extend ext,s.roots.rightSource.extend ext⟩,
    data,s.left,s.right,s.shells,s.reserved,s.unique,s.separate,s.privateHeaders,?_,s.survivors⟩
  intro p hp
  obtain ⟨⟨b,v⟩,back,parent,flag⟩ := s.refs p hp
  exact ⟨⟨b,⟨⟨Extends.read ext v.primary,fun d => Extends.read ext (v.shell d)⟩,v.owned,fun d c own =>
    ⟨(v.rows d c own).1,Extends.read ext (v.rows d c own).2.1,extended_base ext (v.rows d c own).2.2⟩⟩⟩,
    fun d q own => Extends.read ext (back d q own),Extends.read ext parent,Extends.read ext flag⟩

theorem pending_public {s m u v n : Memory} {I dir l r A B es d pre old post xs ids pkt}
    (st : Transition d s m u v n I dir l r A B es pre old post xs ids pkt) {q : Point}
    (mem : q∈(A++B).map Cell.point) : ∃ b,HasPayload v.heap ⟨locate es q,b,q⟩ := by
  obtain ⟨b,h⟩ := (st.model.input.ready.indexed.refs q mem).1
  obtain ⟨side,c,own,id⟩ := h.owned
  obtain ⟨same,_,row,lk,x,y⟩ := h.rows side c own
  have prev : HasPayload s.heap ⟨locate es q,b,q⟩ :=
    ⟨h.primary,row,id ▸ lk,same ▸ x,same ▸ y⟩
  have patch := (Retained.extend_patch st.model.input.ext).trans st.model.run.patch
  exact ⟨b,st.splice.payload _ ⟨patch.payload _ _ _ (.inl rfl) prev.1,patch.base prev.2⟩⟩

end DCH.Merger.Physical.TwoSource

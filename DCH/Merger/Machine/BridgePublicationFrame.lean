module

public import DCH.Merger.Machine.BridgeFiniteBirth

/-! Exact field footprint of one equality publication. Old mixed edges
whose two endpoints survive retain their opposite-contact fields even
when other rooms at the same point change. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CrossingRoute
open PointerMachine FingerTree.Code SourceSplice Overlay Capture Retarget
open scoped Classical

def Writable (loc : Point→ℕ) (room : Point→Bool→ℕ) (i : ℕ) (e : Point×Point) (search : Bool) (j : ℕ) (f : Fin 9) :=
  (j=i ∧ (f=2 ∨ f=3)) ∨
  ((j=room e.1 true ∨ j=room e.2 false) ∧ (f=0 ∨ f=1 ∨ (search=true ∧ f=2))) ∨
  (search=true ∧ j=loc e.2 ∧ f=5)

theorem outside_write {h : Storage} {a j : ℕ} {d f : Fin 9} {w : Word} (safe : ¬(j=a ∧ f=d)) :
    read (setField h a d w) j f=read h j f := by
  by_cases live : a∈h.keys
  · simp [set_read live,safe]
  · have missing : h.lookup a=none := Finmap.lookup_eq_none.mpr (fun m => live (Finmap.mem_keys.mpr m))
    simp [setField,missing]

theorem Updated.frame {J h k loc room i z e g a b searched rev xs} (bound : Updated J h k loc room i z e g a b searched rev xs) :
    k.keys=h.keys ∧ ∀j f,¬Writable loc room i e searched j f → read k j f=read h j f := by
  obtain ⟨x,y,_,_,_,_,_,_,write⟩ := bound.slots
  rw [write]
  constructor
  · cases searched <;> simp [labelHeap,Data.paint_keys,Data.reface_keys,set_keys]
  · intro j f safe
    cases searched <;>
      simp only [Writable,Bool.false_eq_true, false_and,true_and,or_false] at safe <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,labelHeap,Data.paint,Data.reface] <;>
      repeat' rw [outside_write (by tauto)]

theorem surviving_distinct {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post) {z e l r}
    (new_ : Assigned (I.replace d p L) z e) (active : activeTag pre.getLast? post.head? z)
    (old : Adjacent (upperVertices I.points) l r) (lp : l≠p) (rp : r≠p) :
    l≠e.1 ∧ r≠e.2 := by
  have prior := adjacent_persists old legal.union_shrinks
    (retains_input (upperVertices_subset _ old.1) lp) (retains_input (upperVertices_subset _ old.2.1) rp)
  have fresh := window_edge_new legal gone cut new_.1 ((activeTag_iff legal gone cut new_).mp active)
  have ne : (l,r)≠(e.1,e.2) := by
    intro eq;obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq;exact fresh old
  rcases edges_ordered upperVertex_x_injective prior new_.1 ne with before|after
  · exact ⟨fun eq => (old.2.2.1.trans_le before).ne (congrArg Prod.fst eq),fun eq => (before.trans_lt new_.1.2.2.1).ne (congrArg Prod.fst eq)⟩
  · exact ⟨fun eq => (new_.1.2.2.1.trans_le after).ne (congrArg Prod.fst eq.symm),fun eq => (after.trans_lt old.2.2.1).ne (congrArg Prod.fst eq.symm)⟩

theorem contacts_after {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (cut : I.visible=pre++p::post) {h k loc room i z e g a b searched rev xs}
    (old : OldContacts I h loc room p)
    (bound : Updated (I.replace d p L) h k loc room i z e g a b searched rev xs)
    (ass : Assigned (I.replace d p L) z e) (searched_ : searched=true → activeTag pre.getLast? post.head? z)
    (idAway : ∀q f,room q f≠i)
    (apart : ∀x∈upperVertices I.points,∀y∈upperVertices (I.replace d p L).points,∀f v,
      room x f=room y v → x=y ∧ f=v) : OldContacts I k loc room p := by
  obtain ⟨keys,frame_⟩ := bound.frame
  have slots (q) (r : Room h loc room q) : Room k loc room q :=
    ⟨(frame_ _ 7 (by simp [Writable])).trans r.first,(frame_ _ 3 (by simp [Writable,idAway])).trans r.second,
      fun v => keys ▸ r.resident v⟩
  constructor
  intro l r was mix lp rp
  obtain ⟨x,y,px,py,lroom,rroom,sep,lfield,rfield⟩ := old.find l r was mix lp rp
  refine ⟨x,y,px,py,slots l lroom,slots r rroom,sep,?_,?_⟩
  · apply Eq.trans _ lfield
    apply frame_
    cases searched
    · simp [Writable,idAway]
    · have far := surviving_distinct legal gone cut ass (searched_ rfl) was lp rp
      have same : room l true≠room e.1 true := fun eq => far.1 (apart _ was.1 _ ass.1.1 _ _ eq).1
      have other : room l true≠room e.2 false := fun eq => Bool.noConfusion (apart _ was.1 _ ass.1.2.1 _ _ eq).2
      simp [Writable,idAway,same,other]
  · apply Eq.trans _ rfield
    apply frame_
    cases searched
    · simp [Writable,idAway]
    · have far := surviving_distinct legal gone cut ass (searched_ rfl) was lp rp
      have same : room r false≠room e.2 false := fun eq => far.2 (apart _ was.2.1 _ ass.1.2.1 _ _ eq).1
      have other : room r false≠room e.1 true := fun eq => Bool.noConfusion (apart _ was.2.1 _ ass.1.1 _ _ eq).2
      simp [Writable,idAway,same,other]

end DCH.Merger.Physical.BridgeCode.CrossingRoute

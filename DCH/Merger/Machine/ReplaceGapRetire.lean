module

public import DCH.Merger.Machine.ReplaceGapRouting

/-! Reclaim the detached pivot, its base, public handle and two incidence
rooms after the gap search. The report will read only surviving rows. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch
open scoped Classical

variable {was : Storage} {t v u : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {prior room : Point→Bool→ℕ}

def SplicePost.retiredRows (post : SplicePost was t I d p L dir l r A B es xs slots) (prior : Point→Bool→ℕ) :=
  [post.guards.old.addr,post.guards.old.base,post.loc p,prior p false,prior p true]

theorem saved_bank_live {src : Bool→List Cell} {bank : Bool→List BridgeCode.Saved} (saved : ∀g,SavedRows v g (src g) (bank g)) :
    (bankIds bank).toFinset⊆v.heap.keys := by
  have rowLive {as : List Arc} (rows : BridgeCode.Directory v.heap as) {i} (hi : i∈as.map Arc.row) : i∈v.heap.keys := by
    induction rows with
    | nil => simp at hi
    | cons a as rd _ _ _ _ ih =>
      rcases List.mem_cons.mp hi with rfl|m
      · exact Retained.read_live rd
      · exact ih m
  have group (g f) {i} (h : i∈groupIds (bank g) f) : i∈v.heap.keys := rowLive ((saved g).rows f) h
  intro i h
  simp only [List.mem_toFinset,bankIds,sideIds,List.mem_append] at h
  rcases h with (h|h)|(h|h) <;> exact group _ _ h

theorem BridgeEntry.live_banks (ent : BridgeEntry post prior v room) : (bankIds post.bank).toFinset⊆v.heap.keys :=
  saved_bank_live ent.scene.saved

def SplicePost.pivotRows (post : SplicePost was t I d p L dir l r A B es xs slots) :=
  [post.guards.old.addr,post.guards.old.base,post.loc p]

structure RetirementLayout (post : SplicePost was t I d p L dir l r A B es xs slots)
    (prior room : Point→Bool→ℕ) : Prop where
  distinct : (post.retiredRows prior).Nodup
  outPort : t.reg 49=.ptr (prior p true)
  pivot : p∈(A++B).map Cell.point
  subset : ∀i∈post.pivotRows,i∈post.retiredRows prior
  separate : ∀q∈(post.chain false++post.chain true).map Cell.point,∀g,∀i∈post.pivotRows,i≠room q g
  banks : ∀i∈post.retiredRows prior,i∉bankIds post.bank
  safe : ∀q∈(post.chain false++post.chain true).map Cell.point,∀g,room q g∉post.retiredRows prior

theorem BridgeEntry.retirement_facts (ent : BridgeEntry post prior v room)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es) (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint dir l r A B es)
    (unique : ∀q∈(A++B).map Cell.point,∀z∈(A++B).map Cell.point,∀f g,prior q f=prior z g → q=z ∧ f=g) :
    RetirementLayout post prior room := by
  let J := I.replace d p L
  let former := (A++B).map Cell.point
  let coords := (post.chain false++post.chain true).map Cell.point
  let drop := post.retiredRows prior
  let base := [post.guards.old.addr,post.guards.old.base,post.loc p]
  have gm : post.guards.old∈cells d A B := (congrArg (fun cs => post.guards.old∈cs) post.guards.source).mpr (List.mem_append_right _ List.mem_cons_self)
  have pm : p∈former := post.guards.point ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in gm)
  have sl := atlas_slots_at atlas arcs pm
  have apart : prior p true≠prior p false := fun eq => Bool.noConfusion (unique p pm p pm true false eq).2
  obtain ⟨nd,oldkeys,out49,roots⟩ := post.retirement_layout legal old sl apart (private_ p pm)
  have baseDrop (i) (hi : i∈base) : i∈drop := by
    simp only [base,List.mem_cons,List.not_mem_nil,or_false] at hi
    simp only [drop,SplicePost.retiredRows,List.mem_cons,List.not_mem_nil,or_false];tauto
  have input : ∀i∈drop,i∈t.heap.keys := by
    intro i hi
    obtain ⟨_,sh,pay⟩ := post.retiring
    have sides (g : Bool) := (slot_word sl g).elim
      (fun h => Retained.read_live (post.privateRows _ (private_ p pm g) _ _ h))
      (fun ⟨_,h⟩ => Retained.read_live (post.privateRows _ (private_ p pm g) _ _ h))
    simp only [drop,SplicePost.retiredRows,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact Retained.read_live pay.1
    · obtain ⟨_,lk,_,_⟩ := pay.2;exact Finmap.mem_of_lookup_eq_some lk
    · exact Retained.read_live sh
    · exact sides false
    · exact sides true
  have offBase (q) (hq : q∈coords) (g i) (hi : i∈base) : i≠room q g := by
    by_cases was_ : q∈former
    · rw [ent.carried q was_];exact fun eq => private_ q was_ g (eq ▸ roots i hi)
    · exact fun eq => ent.freshAway q hq was_ g (eq ▸ input i (baseDrop i hi))
  have bk (i) (hi : i∈drop) : i∉bankIds post.bank := fun h => post.bypasses.2.2 _ h (oldkeys i hi)
  refine ⟨nd,out49,pm,baseDrop,offBase,bk,?_⟩
  intro q hq g hit
  have resident : q∈J.points := by
    obtain ⟨_,_,st⟩ := post.staged;change q∈(I.replace d p L).points;simpa [Inputs.points,←st.left,←st.right,SplicePost.chain] using hq
  have ne : q≠p := fun eq => gone ((congrArg (fun a => a∈J.points) eq).mp resident)
  change room q g∈base++[prior p false,prior p true] at hit
  rcases List.mem_append.mp hit with m|m
  · exact offBase q hq g _ m rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    by_cases was_ : q∈former
    · rw [ent.carried q was_] at m
      exact m.elim (fun eq => ne (unique q was_ p pm _ _ eq).1) (fun eq => ne (unique q was_ p pm _ _ eq).1)
    · have h := ent.freshAway q hq was_ g
      exact m.elim (fun eq => h (eq ▸ input _ (by simp [drop,SplicePost.retiredRows]))) (fun eq => h (eq ▸ input _ (by simp [drop,SplicePost.retiredRows])))

theorem BridgeEntry.retire_gap (ent : BridgeEntry post prior v room)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es) (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint dir l r A B es)
    (unique : ∀q∈(A++B).map Cell.point,∀z∈(A++B).map Cell.point,∀f g,prior q f=prior z g → q=z ∧ f=g)
    {k : Storage} {job} (out : GapResult ent.gapContext I (I.replace d p L) post.guards.right (resetGuard v.heap post.loc post.guards.right) k job)
    (heap : u.heap=eraseAll k (bankIds post.bank))
    (ports : ∀i : Reg,i∉[24,25,26,27,32,42,46] → u.reg i=t.reg i) :
    ∃z,(Rooms.retireRooms d).Runs u z 17 u.size ∧ z.heap=eraseAll u.heap (post.retiredRows prior) ∧
      z.size+5+(bankIds post.bank).length=t.size+2*L.length ∧ (∀i : Reg,i∉[62,63,64] → z.reg i=u.reg i) ∧
      ∀q∈(post.chain false++post.chain true).map Cell.point,∀g,room q g∉post.retiredRows prior := by
  let base := post.pivotRows
  let drop := post.retiredRows prior
  obtain ⟨nd,out49,pm,baseDrop,offBase,bk,safe⟩ := ent.retirement_facts old legal gone atlas arcs private_ unique
  have pass (i) (hi : i∈drop) (f) : read u.heap i f=read k i f := by simp [heap,FingerTree.Code.read,eraseAll_lookup,bk i hi]
  have gapRead (i) (hi : i∈base) (f : Fin 9) (nf : f≠5) : read u.heap i f=read v.heap i f := by
    rw [pass i (baseDrop i hi)]
    exact ((gap_frame out).2 i f (fun e m => ⟨.inl ⟨offBase _ (post.coord_of_vertex m.1.1) true i hi,
      offBase _ (post.coord_of_vertex m.1.2.1) false i hi⟩,.inr nf⟩)).trans (Edit.read_same _ _ _ _ (.inr nf))
  have atP := ent.oldRooms p pm
  have rp : room p=prior p := ent.carried p pm
  have mate := atP.second
  rw [rp] at mate
  have mate' : read u.heap (prior p true) 3=some (.ptr (prior p false)) := by
    rw [pass _ (by simp [drop,SplicePost.retiredRows])]
    exact ((gap_frame out).2 _ 3 (fun _ _ => ⟨.inr (by decide),.inr (by decide)⟩)).trans ((Edit.read_same _ _ _ _ (.inr (show (3 : Fin 9)≠5 by decide))).trans mate)
  have keys : k.keys=v.heap.keys := (gap_frame out).1.trans (Edit.keys ..)
  have freed : u.heap.keys=v.heap.keys \ (bankIds post.bank).toFinset := by rw [heap,eraseAll_keys,keys]
  have inner := atP.resident false
  rw [rp] at inner
  have live : prior p false∈u.heap.keys := freed ▸ Finset.mem_sdiff.mpr ⟨inner,by simpa only [List.mem_toFinset] using bk _ (by simp [SplicePost.retiredRows])⟩
  have shell := (gapRead _ (by simp [base,SplicePost.pivotRows]) 0 (by decide)).trans ent.pivot.2.1
  have pay := base_copy ent.pivot.2.2 (fun j m => gapRead _ (by simp [base,SplicePost.pivotRows]) j (by rcases m with rfl|rfl <;> decide))
  have occ := (gapRead _ (by simp [base,SplicePost.pivotRows]) (SharedHandle.side d) (by cases d <;> decide)).trans ent.pivot.1
  obtain ⟨z,run,sz,er,regs'⟩ := Rooms.retire_rooms d u _ _ _ _ ((ports 0 (by decide)).trans post.retiring.1)
    ((ports 49 (by decide)).trans out49) occ ⟨shell,pay⟩ mate' live nd
  have cardinal := Finset.card_sdiff_add_card_eq_card ent.live_banks
  rw [←freed,List.toFinset_card_of_nodup post.bypasses.1] at cardinal
  change u.size+_=v.size at cardinal
  refine ⟨z,run,er,by rw [sz,cardinal,ent.size],regs',safe⟩

end DCH.Merger.Physical.PaperReplace

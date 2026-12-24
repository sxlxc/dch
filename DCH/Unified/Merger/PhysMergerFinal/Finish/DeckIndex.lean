module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationReplay
import Mathlib.Tactic

/-! Reindexing of shortcuts leaves their two point references and both deck links unchanged. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row)
open DisjointCoreCreate.Incident (Read)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Indexing

variable {M : Layout} {h g k : Heap} {i n : ℕ} {r : Row} {z : SiteData} {d : Bool}
  {us vs : List Reindex.Update} {ss : List SiteData} {w : Word} {j : Fin 10}
  {x : Data} {v : Loc} {P Q : SiteData → Prop}


def DeckField (j : Fin 10) := j.val ≤ 2 ∨ 7 ≤ j.val

private theorem keep_face (write : Reindex.Facing h z d us) (e : Endpoint M h z d)
    (cut : M.cut i = true) (low : DeckField j) (read : Read h i j w) :
    Read (Reindex.apply h us) i j w := by
  obtain ⟨_,_,act⟩ := write
  split at act
  · rename_i hit
    obtain ⟨l,ml,_,_,route⟩ := act
    cases eq : l.hitB with
    | none =>
      rw [eq] at route
      change us = [] at route
      subst us
      exact read
    | some b =>
      rw [eq] at route
      obtain ⟨_,_,dest⟩ := route
      cases pos : l.route with
      | none =>
        rw [pos] at dest
        obtain ⟨a,ma,_,_,t,⟨_,first,ptr⟩,_,k,_,_,_,rfl⟩ := dest
        obtain ⟨_,l',ml',target⟩ := e.ready hit
        cases Option.some.inj ((show (z.endAt d).line = some l from ml).symm.trans ml')
        have data := target.dest (by simp [eq])
        rw [pos] at data
        obtain ⟨v,mv,_,_,org⟩ := data
        cases Option.some.inj ((show l.hitA = some a from ma).symm.trans mv)
        obtain ⟨_,second,tag⟩ := org.ptr
        cases Option.some.inj (first.symm.trans second)
        have ne : t ≠ i := by
          intro same
          have e := (Word.ptr.inj (tag.symm.trans ptr)).trans same
          exact Bool.noConfusion (org.edge.symm.trans ((congrArg M.cut e).trans cut))
        exact Hull.Field.keep read (.inl ne.symm)
      | some t =>
        rw [pos] at dest
        obtain ⟨_,k,_,_,_,rfl⟩ := dest
        unfold DeckField at low
        exact Hull.Field.keep read (.inr (by fin_cases k <;> simp [cutFields] <;> omega))
  subst us
  exact read

private theorem keep_writes (a : Reindex.Writes h z d us) (only_ : Only M us)
    (pins : Endpoint M h z d) (cut : M.cut i = true) (low : DeckField j) (read : Read h i j w) :
    Read (Reindex.apply h us) i j w := by
  obtain ⟨os,hs,rfl,o,b⟩ := a
  have first : Only M os := fun u m => only_ _ (List.mem_append_left _ m)
  rw [Reindex.apply,List.foldl_append]
  apply keep_face b (pins.keep (first.keeps h)) cut low
  obtain ⟨_,_,act⟩ := o
  split at act
  · obtain ⟨_,_,_,_,rfl⟩ := act
    unfold DeckField at low
    exact Hull.Field.keep read (.inr (by dsimp only; split <;> omega))
  subst os
  exact read

private theorem keep_path (a : Reindex.Path h ss us) (only_ : Only M us)
    (pins : Pins M h ss) (cut : M.cut i = true) (low : DeckField j) (read : Read h i j w) :
    Read (Reindex.apply h us) i j w := by
  induction a with
  | nil => exact read
  | @cons h z ss lo hi us l r _ _ ih =>
    have first : Only M lo := fun u m =>
      only_ _ (List.mem_append_left _ (List.mem_append_left _ m))
    have second : Only M hi := fun u m =>
      only_ _ (List.mem_append_left _ (List.mem_append_right _ m))
    have third : Only M us := fun u m => only_ _ (List.mem_append_right _ m)
    have same := first.keeps h
    have next := same.trans (second.keeps _)
    have left := keep_writes l first (pins z List.mem_cons_self false) cut low read
    have right := keep_writes r second ((pins z List.mem_cons_self true).keep same) cut low left
    rw [Reindex.apply,List.foldl_append,List.foldl_append]
    exact ih third (fun z m d => (pins z (.tail _ m) d).keep next) right

variable {l t : Segment} {f : Fin 10} {V : ℕ → Prop}
theorem Survey.cut_field (s : Survey M V x h l t) (done : Finished M V h l t us vs)
    (active : M.mutable i) (cut : M.cut i = true) (low : DeckField j) (read : Read h i j w) :
    Read (siteHeap (replaces l us) (replaces t vs) h) i j w := by
  have left := s.low.start s.west s.pins
  have right := s.high.start s.east s.pins
  have frame := s.high.frame s.east s.pins s.clear
  have apart := separated s.low s.high s.west s.east s.disjoint s.side
  have tail := done.west.after apart frame right
  obtain ⟨_,lk,eq⟩ := keep_path (ss:=l.fresh) done.west.ready.slots done.west.only
    left.pins cut low read
  obtain ⟨_,rd,key⟩ := keep_path (ss:=t.fresh) done.east.ready.slots done.east.only
    tail.pins cut low (w:=w) ⟨_,(done.west.index _ active).trans lk,eq⟩
  exact ⟨_,(done.east.index _ active).trans rd,key⟩

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish

module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationReplay
import Mathlib.Tactic

/-! Trace the four owner pointers and the two origin pointers during a single physical reindexing step. -/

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

/-- A known write, or authentication that the listed updates left this column untouched. -/
def Through (h g : Heap) (i : ℕ) (j : Fin 10) (P : SiteData → Prop) : Prop :=
  (∃ z, P z ∧ Read g i j (.ptr z.addr)) ∨
    (∀ z, ¬P z) ∧ ∀ w, Read h i j w → Read g i j w

theorem Through.adapt (l : Through h g i j P) (eq : ∀ z, P z ↔ Q z) :
    Through h g i j Q := (funext (fun z => propext (eq z)) : P = Q) ▸ l

theorem Through.step (l : Through h g i j P) (r : Through g k i j Q) :
    Through h k i j (fun z => P z ∨ Q z) := by
  rcases r with ⟨z,m,lk⟩|⟨no,keep⟩
  · exact .inl ⟨_,.inr m,lk⟩
  rcases l with ⟨z,m,lk⟩|⟨none,old⟩
  · exact .inl ⟨_,.inl m,keep _ lk⟩
  exact .inr ⟨fun z => not_or.mpr ⟨none z,no z⟩,fun w rd => keep w (old w rd)⟩

theorem Through.keep (l : Through h g i j P) (same : ∀ w, Read g i j w → Read k i j w) :
    Through h k i j P := by
  rcases l with ⟨z,m,lk⟩|⟨no,old⟩
  · exact .inl ⟨_,m,same _ lk⟩
  exact .inr ⟨no,fun w rd => same w (old w rd)⟩

def oi (d : Bool) : Fin 10 := if d then 4 else 5

def Installs (j : Fin 10) (v : Loc) (d : Bool) (z : SiteData) :=
  j = oi d ∧ OriginAt z d v

private theorem origin (write : Reindex.origin h z d us) (e : Endpoint M h z d)
    (uniq : UniqueAddress M x) (mv : v ∈ x.all) (mz : (z.endAt d).vertex ∈ x.all) (j : Fin 10) :
    Through h (Reindex.apply h us) (M.index v) j (fun a => z = a ∧ Installs j v d a) := by
  obtain ⟨_,_,act⟩ := write
  split at act
  · rename_i hit
    obtain ⟨_,i,⟨_,lk,at_⟩,live,rfl⟩ := act
    obtain ⟨_,rd,ptr⟩ := (e.ready hit).1.ptr
    cases Option.some.inj (lk.symm.trans rd)
    obtain rfl := Word.ptr.inj (ptr.symm.trans at_)
    by_cases same : j = oi d ∧ (z.endAt d).vertex = v
    · refine .inl ⟨z,⟨rfl,same.1,hit,same.2⟩,?_⟩
      rw [same.1,←same.2]
      exact Hull.Field.set _ (Finmap.mem_keys.mpr live) _ _
    refine .inr ⟨?_,?_⟩
    · rintro _ ⟨rfl,h,_,v⟩
      exact same ⟨h,v⟩
    intro w lk
    apply Hull.Field.keep (h:=h) lk
    by_cases eq : j = oi d
    · exact .inl fun a => same ⟨eq,uniq.inject _ mz _ mv a.symm⟩
    exact .inr eq
  rename_i off
  subst us
  refine .inr ⟨?_,fun _ a => a⟩
  rintro _ ⟨rfl,_,hit,_⟩
  exact off hit

private theorem keep_facing (write : Reindex.Facing h z d us) (e : Endpoint M h z d)
    (off : M.cut i = false) (low : j.val < 6) (read : Read h i j w) :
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
        obtain ⟨a,_,_,_,t,_,_,k,_,_,_,rfl⟩ := dest
        exact Hull.Field.keep read (.inr (by fin_cases k <;> simp [edgeFields] <;> omega))
      | some t =>
        rw [pos] at dest
        obtain ⟨_,k,_,_,_,rfl⟩ := dest
        obtain ⟨_,l',ml',target⟩ := e.ready hit
        cases Option.some.inj ((show (z.endAt d).line = some l from ml).symm.trans ml')
        have cut := target.dest (by simp [eq])
        rw [pos] at cut
        have ne : t ≠ i := by intro e;subst t;exact Bool.noConfusion (cut.2.2.symm.trans off)
        exact Hull.Field.keep read (.inl ne.symm)
  subst us
  exact read

theorem through_end (write : Reindex.Writes h z d us) (only_ : Only M us) (e : Endpoint M h z d)
    (uniq : UniqueAddress M x) (mv : v ∈ x.all) (mz : (z.endAt d).vertex ∈ x.all)
    (off : M.cut (M.index v) = false) (low : j.val < 6) :
    Through h (Reindex.apply h us) (M.index v) j (fun a => z = a ∧ Installs j v d a) := by
  obtain ⟨os,hs,rfl,o,w⟩ := write
  have first : Only M os := fun u m => only_ _ (List.mem_append_left _ m)
  rw [Reindex.apply,List.foldl_append]
  exact (origin o e uniq mv mz j).keep
    (fun _ m => keep_facing w (e.keep (first.keeps h)) off low m)

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish

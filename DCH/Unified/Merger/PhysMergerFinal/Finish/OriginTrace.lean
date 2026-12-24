module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OriginPath
import Mathlib.Tactic

/-! Origin pointers after reindexing match all fresh and retained sites when each origin occurs on at most one relevant side. -/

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

theorem Through.contacts {a : IncidentRec} {index : ℕ}
    (t : Through h g index j (WritesAt v j ss)) (low : j.val < 4)
    (new : g.lookup index = some (incidentRow a)) (old : h.lookup index = some r) :
    incidentRow a j = r j := by
  rcases t with ⟨z,⟨_,d,hj,_⟩,_⟩|⟨_,keep⟩
  · cases d <;> simp [oi] at hj <;> omega
  obtain ⟨_,lk,v⟩ := keep _ ⟨_,old,rfl⟩
  cases Option.some.inj (new.symm.trans lk)
  exact v

def Cites (h : Heap) (i : ℕ) (v : Loc) (d : Bool) (ss : List SiteData) :=
  ∀ k, Read h i (oi d) (.ptr k) ↔ ∃ z ∈ ss, OriginAt z d v ∧ k = z.addr

theorem Through.cites {carry full : List SiteData}
    (t : Through h g i (oi d) (WritesAt v (oi d) ss))
    (order : ∀ z, z ∈ full ↔ z ∈ ss ∨ z ∈ carry)
    (uniq : Origins.Unique d v full)
    (prev : Cites h i v d carry)
    (live : i ∈ h) :
    Cites g i v d full := by
  have claim (z) : WritesAt v (oi d) ss z ↔ z ∈ ss ∧ OriginAt z d v := by
    refine and_congr_right fun _ => ⟨?_,fun m => ⟨d,rfl,m⟩⟩
    rintro ⟨b,e,ok⟩
    have eq : d = b := by cases d <;> cases b <;> simp [oi] at e ⊢
    exact eq.symm ▸ ok
  rcases t with ⟨z,match_,⟨r,lk,v⟩⟩|⟨no,keep⟩
  · have m := (claim z).mp match_
    have at_ := (order z).mpr (.inl m.1)
    intro n
    constructor
    · rintro ⟨_,rd,p⟩
      cases Option.some.inj (lk.symm.trans rd)
      exact ⟨z,at_,m.2,Word.ptr.inj (p.symm.trans v)⟩
    rintro ⟨y,my,mh,rfl⟩
    obtain rfl := uniq _ at_ m.2 _ my mh
    exact ⟨_,lk,v⟩
  intro n
  constructor
  · rintro ⟨_,rd,p⟩
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp live
    obtain ⟨_,hold,e⟩ := keep _ ⟨_,lk,rfl⟩
    cases Option.some.inj (hold.symm.trans rd)
    obtain ⟨z,m,at_⟩ := (prev n).mp ⟨_,lk,e.symm.trans p⟩
    exact ⟨z,(order z).mpr (.inr m),at_⟩
  rintro ⟨y,my,mh,e⟩
  have m := ((order y).mp my).resolve_left fun m => no _ ((claim y).mpr ⟨m,mh⟩)
  exact keep _ ((prev n).mpr ⟨_,m,mh,e⟩)

theorem cites_iff {a : IncidentRec} (lk : h.lookup i = some (incidentRow a)) (d : Bool) :
    Read h i (oi d) (.ptr n) ↔ Origins.get a d = some n := by
  have at_ : incidentRow a (oi d) = optPtr (Origins.get a d) := by cases d <;> rfl
  have iff : optPtr (Origins.get a d) = .ptr n ↔ Origins.get a d = some n := by
    cases Origins.get a d <;> simp [optPtr]
  rw [←iff,←at_]
  refine ⟨?_,fun p => ⟨_,lk,p⟩⟩
  rintro ⟨_,rd,p⟩
  cases Option.some.inj (lk.symm.trans rd)
  exact p

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish

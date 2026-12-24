module

public import DCH.Parametric.BucketClassify
import Mathlib.Tactic

/-! Historical endpoints, event records and page backlinks are permanent
during the reclassification of a saved incidence list. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native.Historical
open PointerMachine HeapFrame Incidence
open Sentinels.Symbolic.RecordKeys
open Registry.Native (Directory Extra)
open scoped Classical

def archive (c : Directory) (h : Rows 6) := Arena.clearedRows h c.areaAll.toList
def Preserves (h k : Rows 6) := ∀i r,h.lookup i=some r → k.lookup i=some r

theorem archive_kept (c : Directory) (h : Rows 6) : Preserves (archive c h) h := by
  intro i r rd;simp only [archive,Arena.clearedRows_lookup,Finset.mem_toList] at rd;split at rd <;> simp_all

theorem archive_mono {c : Directory} {h k : Rows 6} (keep : Preserves h k) : Preserves (archive c h) (archive c k) := by
  intro i r rd;simp only [archive,Arena.clearedRows_lookup,Finset.mem_toList] at *
  split at rd <;> simp_all
  exact keep i r rd

theorem archive_eq {c : Directory} {h k : Rows 6} (same : ∀i,i∉c.areaAll → k.lookup i=h.lookup i) :
    archive c k=archive c h := by
  apply Finmap.ext_lookup;intro i;simp only [archive,Arena.clearedRows_lookup,Finset.mem_toList]
  by_cases hi : i∈c.areaAll <;> simp [hi,same]

theorem SideAt.mono {fb tag h k a x} (rep : SideAt fb tag h a x) (keep : Preserves h k) : SideAt fb tag k a x := by
  refine ⟨rep.1.mono ?_,rep.2⟩
  intro i r read
  rw [Arena.project_lookup] at read ⊢
  obtain ⟨v,rd,eq⟩ := Option.map_eq_some_iff.mp read
  rw [keep i v rd];simpa using eq

theorem Endpoints.mono {c e fb tag h k b i} (old : Endpoints c e fb tag h b i) (keep : Preserves h k) : Endpoints c e fb tag k b i := by
  obtain ⟨lo,hi,x,y,l,r⟩ := old.keys
  exact ⟨_,_,x,y,l.mono keep,r.mono keep⟩

theorem EventAt.mono {c page fb tag h k ev a} (old : EventAt c page fb tag h ev a) (keep : Preserves h k) : EventAt c page fb tag k ev a := by
  obtain ⟨row,sep,rd,x,y,z,v,key⟩ := old.record
  refine ⟨⟨row,sep,keep _ _ rd,x,y,z,v,key.mono keep⟩,?_⟩
  intro i member;obtain ⟨live,row,rd,back⟩ := old.heads i member;exact ⟨live,row,keep _ _ rd,back⟩

end DCH.IntervalTree.BucketMemory.Native.Historical

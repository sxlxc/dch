module

public import DCH.Unified.Merger.MergerInit.Columns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Selection

/-- The selection rows and the band rows have different successor fields.
Each chain can be transferred to a directory slot or released separately. -/
structure ListHeap (field : Fin 10) (h : Rows 10) (w : Word) : Prop where
  path : ∃ ids, h.keys = ids.toFinset ∧ ids.Nodup ∧ Spine field h w ids

theorem ListHeap.empty (field) : ListHeap field ∅ .nil :=
  ⟨[],by simp,by simp,rfl⟩

theorem ListHeap.push {f h w} (a : ListHeap f h w) {i : ℕ} (new : i ∉ h)
    {r : Row} (link : r f = w) : ListHeap f (h.insert i r) (.ptr i) := by
  obtain ⟨xs,k,n,path⟩ := a.path
  have fresh : i ∉ xs := by rw [← List.mem_toFinset,← k];exact new
  refine ⟨i::xs,by rw [keys_insert_eq,k,List.toFinset_cons],List.nodup_cons.mpr ⟨fresh,n⟩,
    rfl,r,Finmap.lookup_insert _,?_⟩
  rw [link];exact path.mono fun _ m => Finmap.lookup_insert_of_ne _ (fun e => fresh (e ▸ m))

structure Owned (f h : Rows 10) (bands items : Word) : Prop where
  parts : ∃ b m, h = b ∪ m ∪ f ∧ b.Disjoint m ∧ (b ∪ m).Disjoint f ∧
    ListHeap 2 b bands ∧ ListHeap 9 m items

variable {f h : Rows 10} {bands items : Word} {i : ℕ} {r : Row}

theorem Owned.empty (f) : Owned f f .nil .nil :=
  ⟨∅,∅,by simp,fun _ m _ => Finmap.notMem_empty m,by simp;exact fun _ m _ => Finmap.notMem_empty m,
    .empty _,.empty _⟩

theorem Owned.band (a : Owned f h bands items) (new : i ∉ h) (link : r 2 = bands) :
    Owned f (h.insert i r) (.ptr i) items := by
  obtain ⟨b,m,rfl,d,s,l,k⟩ := a.parts
  simp only [Finmap.mem_union,not_or] at new
  refine ⟨b.insert i r,m,?_,rows_disjoint_insert_left d new.1.2,?_,l.push new.1.1 link,k⟩
  · rw [rows_insert_union new.2,rows_insert_union new.1.2]
  rw [← rows_insert_union new.1.2];exact rows_disjoint_insert_left s new.2

theorem Owned.entry (a : Owned f h bands items) (new : i ∉ h) (link : r 9 = items) :
    Owned f (h.insert i r) bands (.ptr i) := by
  obtain ⟨b,m,rfl,d,s,l,k⟩ := a.parts
  simp only [Finmap.mem_union,not_or] at new
  have dis := rows_disjoint_insert_left (row:=r) (rows_disjoint_comm d) new.1.1
  have eq : b ∪ m.insert i r = (b ∪ m).insert i r := by
    rw [rows_union_comm (rows_disjoint_comm dis),← rows_insert_union new.1.1,
      rows_union_comm (rows_disjoint_comm d)]
  exact ⟨b,m.insert i r,by rw [eq,rows_insert_union new.2],rows_disjoint_comm dis,
    by rw [eq];exact rows_disjoint_insert_left s new.2,l,k.push new.1.2 link⟩

theorem Owned.release {s : Mem} (a : Owned f s.heap (s.reg 10) (s.reg 12)) :
    ∃ t, (Routine.seq 8 (freeSpine 2 10 7 8) (freeSpine 9 12 7 8)).Runs s t
      (7*(s.size-f.keys.card)+7) s.size ∧ t.heap = f := by
  obtain ⟨b,m,eq,d,sf,l,k⟩ := a.parts
  obtain ⟨xs,bk,bn,bp⟩ := l.path
  obtain ⟨ys,mk,mn,mp⟩ := k.path
  obtain ⟨bf,mf⟩ := rows_disjoint_union_left.mp sf
  obtain ⟨u,go,hu,_,_,save⟩ := freeSpine_runs 2 10 7 8 (by decide) (by decide) (by decide)
    (eq.trans (rows_union_assoc ..)) (rows_disjoint_union_right.mpr ⟨d,bf⟩) bk bn bp
  obtain ⟨t,run,out,_⟩ := freeSpine_runs 9 12 7 8 (by decide) (by decide) (by decide)
    hu mf mk mn (by rw [save 12 (by decide) (by decide) (by decide)];exact mp)
  refine ⟨t,(Routine.seq_runs 8 go run).mono ?_ (max_le le_rfl go.output_size),out⟩
  rw [Store.size,eq,rows_union_card sf,rows_union_card d,bk,mk,List.toFinset_card_of_nodup bn,
    List.toFinset_card_of_nodup mn]
  omega

end Selection
end DCH.Unified.Merger.MergerInit

module

public import DCH.Unified.Merger.MergerInit.PackBands
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Packed

def pull : Step 16 10 := .seqList [.read 0 0 4,.read 0 1 5,.read 0 2 0]
def copyCuts : CertRefine.Program := repeatWhileNeq 0 8 8
  (.seq 8 (pull.toRoutine 8) ((push 8).toRoutine 8))

theorem copyCuts_runs {s : Mem} {f : Rows 10} {xs : List Cell} {cs : List SymShortcut}
    {ids : List ℕ} (a : Out f s xs) (e : s.reg 0 = Arena.front ids .nil)
    (c : ShortcutCells f f cs ids) :
    ∃ t, copyCuts.Runs s t (41*cs.length+1) (s.size+cs.length) ∧
      Out f t ((cs.map cut).reverse ++ xs) := by
  induction cs generalizing s xs ids with
  | nil =>
    cases ids with
    | nil => exact ⟨s,(whileNeq_done (e.trans a.nil.symm)).mono le_rfl le_rfl,a⟩
    | cons => contradiction
  | cons x cs ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨⟨r,l,u,lk,p,q,next,v,w⟩,tail⟩ := c
      change s.reg 0 = .ptr i at e
      let t := ((s.put 4 (r 0)).put 5 (r 1)).put 0 (r 2)
      have ev : pull.exec s = some t := by
        simp +decide [pull,Step.seqList,Step.exec,t,Store.put,e,a.inc _ _ lk]
      have b : Out f t xs := a.keep rfl (by simp +decide [t,Store.put]) (by simp +decide [t,Store.put])
      obtain ⟨z,run,out,k⟩ := push_runs b 8 (p:=x.left) (q:=x.right)
        ⟨l,by simp +decide [t,Store.put,p],v⟩ ⟨u,by simp +decide [t,Store.put,q],w⟩
      obtain ⟨y,go,d⟩ := ih out (k.zero.trans (by simp [t,Store.put,next])) tail
      have ne : s.reg 0 ≠ s.reg 8 := by simp [e,a.nil]
      have beginRun : (pull.toRoutine 8).Runs s t 5 s.size := (Step.sound _ _ ev).1
      have st : t.size = s.size := rfl
      have sz := run.output_size
      rw [List.length_cons]
      refine ⟨_,(whileNeq_step ne (Routine.seq_runs 8 beginRun run) go).mono
        (by omega) (by omega),?_⟩
      simpa [cut] using d

def shortcuts : CertRefine.Program := .seq 8 (beginList.toRoutine 8) copyCuts

theorem shortcuts_runs {s : Mem} {cs : List SymShortcut} (b : CutRows s.heap (s.reg 0) cs) :
    ∃ t, shortcuts.Runs s t (41*cs.length+5) (s.size+cs.length) ∧
      Out s.heap t (cs.map cut).reverse := by
  obtain ⟨u,go,a,e⟩ := begin_runs s
  obtain ⟨_,hd,cells⟩ := b
  obtain ⟨t,run,c⟩ := copyCuts_runs a (e.trans hd) cells
  have sz := go.output_size
  exact ⟨_,(Routine.seq_runs 8 go run).mono (by omega) (by omega),by simpa using c⟩

theorem place_length (gs : List SymGap) (ms : List Marker) :
    ((place gs ms).flatMap Gaps.Band.gaps).length ≤ gs.length+2*ms.length := by
  induction gs generalizing ms with
  | nil => simp [place]
  | cons g gs ih =>
    have n : (takeBand g ms).taken.length+(takeBand g ms).rest.length = ms.length :=
      (MarkerGap.readWhile_cost ..).1
    have sub : (keepBand g (takeBand g ms).taken).length ≤ (takeBand g ms).taken.length :=
      List.length_filter_le ..
    have tail := ih (takeBand g ms).rest
    simp only [place,List.flatMap_cons,List.length_append,Gaps.Band.gaps,split_length,List.length_map,
      List.length_cons]
    omega

theorem lengths (I : Inputs) (d : Bool) :
    let bs := initialBands I d
    let n := 1+I.left.length+I.right.length
    (cuts I d).length ≤ (bs.flatMap Gaps.Band.gaps).length ∧
      (bs.flatMap Gaps.Band.gaps).length ≤ 16*n := by
  refine ⟨symGapScan_length_le _ _,(place_length ..).trans ?_⟩
  have a := (windows_length _).trans (events_length I d)
  have b : (greedy none (Ray.stream I d)).length ≤ I.left.length+I.right.length+4 := by
    apply ((greedy_sub ..).length_le.trans (Sweep.length_markers ..)).trans
    cases d <;> simp [source,west,east,wrap]
  omega

end Packed
end DCH.Unified.Merger.MergerInit

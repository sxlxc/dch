module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowInputs
public import DCH.Merger.Machine.ClippedJoinedChain
import Mathlib.Tactic

/-! The stitch exposes direct fingers on the two exterior wings. Both guard searches start at those fingers and examine each crossed column only once. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def locateBand := Routine.seq 5 (prepare.code 5) (Routine.seq 5 (seek false) (seek true))
def lower (x : ℝ) := MarkerGap.readWhile (accept false x)
def upper (x : ℝ) := MarkerGap.readWhile (accept true x)

theorem locate_band (s t : Mem) {i j lo hi a b c loc base}
    (heap : s.heap=t.heap)
    (chain : JoinedChain t base a c b loc) (first : s.reg 60=.ptr i) (last : s.reg 61=.ptr j)
    (left : Column s.heap i lo) (right : Column s.heap j hi)
    (start : s.reg 147=wingEnd loc a) (end_ : s.reg 148=wingEnd loc b)
    (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    let l := lower lo.1 a
    let r := upper hi.1 b
    ∃v,locateBand.Runs s v (15*(l.visits+r.visits+1)) s.size ∧ v.heap=s.heap ∧
      v.reg 173=wingEnd loc l.rest ∧ v.reg 174=wingEnd loc r.rest ∧
      ∀i : Reg,i.val<173 → v.reg i=s.reg i := by
  obtain ⟨u,run,hu,ar,br,⟨x,xp,xn,xd⟩,⟨y,yp,yn,yd⟩,kept⟩ := prepare_exec s first last left right
  have ll : Links u.heap 1 (a.map loc) .nil := by
    rw [hu,heap]
    have h := chain.threads.backward
    rw [List.reverse_append,List.reverse_append,←List.append_assoc,List.map_reverse,List.reverse_reverse] at h
    exact ((links_append ..).mp h).2
  have rl : Links u.heap 6 (b.map loc) .nil := by
    rw [hu,heap];exact ((links_append ..).mp chain.threads.forward).2
  have rows (p) (hit : p∈a++b) : Column u.heap (loc p) p := by
    rw [hu,heap]
    obtain ⟨v,st,num,_,den⟩ := chain.exterior p hit
    exact ⟨_,st.1,by rw [num,st.2.1],den⟩
  have empty := (kept _ (by decide)).trans null
  have z := (kept _ (by decide)).trans zero
  obtain ⟨w,lrun,hw,back,save⟩ := run_seek u false loc lo.1 a ll
    (fun p m => rows p (List.mem_append_left _ m)) (ar.trans start) xp xn xd empty z
  obtain ⟨v,rrun,hv,front,retain⟩ := run_seek w true loc hi.1 b (hw ▸ rl)
    (fun p m => hw ▸ rows p (List.mem_append_right _ m)) ((save _ (by decide)).trans (br.trans end_)) yp
    ((save _ (by decide)).trans yn) ((save _ (by decide)).trans yd)
    ((save _ (by decide)).trans empty) ((save _ (by decide)).trans z)
  have peak : u.size=s.size := congrArg (fun h : Storage => h.keys.card) hu
  have sz : w.size=u.size := congrArg (fun h : Storage => h.keys.card) hw
  have both := Routine.seq_runs 5 (prepare.sound 5 run).1 (Routine.seq_runs 5 lrun rrun)
  have cost : prepare.cost≤13 := by decide
  refine ⟨v,both.mono (by dsimp [lower,upper];omega) (by omega),hv.trans (hw.trans hu),
    (retain 173 (by decide)).trans back,front,?_⟩
  intro i low
  have free (d : Bool) : i∉wingRegs d := by
    have diff (j : Reg) (hi : 173≤j.val) : i≠j := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
    simp [wingRegs,diff _ (show 173≤(scanReg d).val by cases d <;> decide),
      diff 176 (by decide),diff 177 (by decide),diff 178 (by decide)]
  exact (retain _ (free true)).trans ((save _ (free false)).trans (kept _ low))

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

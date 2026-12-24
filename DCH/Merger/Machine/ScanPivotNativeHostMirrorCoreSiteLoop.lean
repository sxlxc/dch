module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSiteStep
import Mathlib.Tactic

/-! Every station receives the corresponding cut from splitSites. The only moving-array traversal progresses monotonically from one cut to the next, charging each crossed key once. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

theorem site_loop (s : Mem) {L loc i stop xs} (arr : ColumnArray L)
    (sorted : L.Pairwise fun p q => p.1<q.1) (th : Thread s.heap L loc)
    (prior : AtRank L loc arr.keys.first (s.reg 146) (s.reg 147))
    (at_ : s.reg 148=.ptr i) (end_ : s.reg 61=.ptr stop)
    (line : Line s.heap i stop xs) (order : (columns xs).Pairwise (·≤·))
    (valid : ∀x∈columns xs,arr.Valid x ∧ InnerSpan L x)
    (empty : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (test : s.reg 142=flagAt i stop)
    (base : Finset ℕ) (old : base⊆s.heap.keys) :
    ∃t,siteLoop.Runs s t (feeAt arr xs) (s.size+xs.length) ∧ t.size=s.size+xs.length ∧ Grows s.heap t.heap ∧
      Frames t.heap loc base (s.reg 146) (s.reg 147) (s.reg 149) xs
        (arr.splitSites (columns xs)).cuts (t.reg 149) ∧
      t.reg 148=.ptr stop ∧ ∀i : Reg,i.val<146 → i≠142 → t.reg i=s.reg i := by
  induction xs generalizing s arr i base with
  | nil =>
    cases line with
    | done i =>
      have off : (Comparison.less 19 142).target s=some false := by norm_num [Comparison.target,zero,test,flagAt]
      exact ⟨s,(Routine.while_done (body:=siteStep) (reg:=5) off).mono (by unfold feeAt;omega)
        (by simp),by simp,.refl _,.done ..,at_,fun _ _ _ => rfl⟩
  | cons station tail ih =>
    cases line with
    | @step i j stop p rem ne next col later =>
      have on_ : (Comparison.less 19 142).target s=some true := by norm_num [Comparison.target,zero,test,flagAt,ne]
      have touch := valid p.1 List.mem_cons_self
      obtain ⟨u,cost,first,size,grow,entry,bit,now,begin_,last,⟨row,separate⟩,keep,charge⟩ :=
        site_step s arr sorted th prior at_ end_ next col touch.1 touch.2 empty zero
      have live : insert row.id base⊆u.heap.keys :=
        Finset.insert_subset_iff.mpr ⟨Retained.read_live row.prev,old.trans grow.1⟩
      have order' := List.pairwise_cons.mp order
      have good (x) (mem : x∈columns tail) : (arr.right p.1).Valid x ∧ InnerSpan L x := by
        have x_ := valid x (.tail _ mem)
        exact ⟨arr.valid_right touch.1 x_.1 (order'.1 x mem),x_.2⟩
      obtain ⟨t,rest,sz,g,frames,done_,saved⟩ := ih u (arr.right p.1) (th.grows grow) now entry
        ((keep _ (by decide) (by decide)).trans end_) (later.grows grow) order'.2 good
        ((keep _ (by decide) (by decide)).trans empty) ((keep _ (by decide) (by decide)).trans zero) bit _ live
      have run := Routine.while_step on_ first rest
      refine ⟨t,run.mono ?_ ?_,?_,grow.trans g,?_,done_,fun i low no => (saved i low no).trans (keep i low no)⟩
      · simp only [feeAt,List.length_cons];omega
      · rw [List.length_cons];omega
      · rw [List.length_cons];omega
      simp only [columns,List.map_cons,ColumnArray.splitSites,ColumnArray.align_spec]
      exact .step begin_ last (row.grow g) (fun bad => separate (old bad)) frames

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

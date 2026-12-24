module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreReuseFrames
import Mathlib.Tactic

/-! Reverse the frame stack in place. The proof follows the outer list order, and the continuation composes the one PM loop in its actual opposite order. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def reclassify : Routine R F := .repeatWhile (.less 19 157) 5 (markRow.code 5)

def Partial (s t : Mem) (n : ℕ) :=
  ∀u k m,reclassify.Runs t u k m → reclassify.Runs s u (k+32*n) (max s.size m)

theorem Frames.reverse {h loc L base a b start xs ys ptr}
    (frames : Frames h loc (L:=L) base a b start xs ys ptr) (s : Mem) (initial : s.heap=h)
    (top : s.reg 149=ptr) (clear : s.reg 150=.nil) (none_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (flag_ : s.reg 157=reuseBit ptr) (heights : ∀z∈xs,Sample h z.1 z.2) :
    ∃t,Partial s t xs.length ∧ Preserved h t.heap base ∧
      Directed t.heap loc base a b start xs ys (t.reg 150) ∧ t.reg 149=start ∧ t.reg 157=reuseBit start ∧
      ∀i : Reg,i.val<149 → t.reg i=s.reg i := by
  induction frames with
  | done =>
    refine ⟨s,fun u k m run => run.mono (by simp) (le_max_right ..),
      ⟨congrArg Finmap.keys initial,fun _ _ _ => by rw [initial]⟩,?_,top,flag_,fun _ _ => rfl⟩
    rw [clear]
    exact .done ..
  | @step base a b c d start row rest z p value xs ys array left right stored fresh tail ih =>
    obtain ⟨u,call,old,out,pointer,bit,regs⟩ := ih top flag_ (fun x m => heights x (.tail _ m))
    let cell := stored.retain old
    have data : Descriptor u.heap (u.reg 149) start c d (.ptr z) value := by rw [pointer];exact cell
    have hit := old.sample (heights (z,p) List.mem_cons_self)
    have nil_ := (regs 5 (by decide)).trans none_
    have go : (Comparison.less 19 157).target u=some true := by
      norm_num [Comparison.target,bit,reuseBit,stored.port,(regs 19 (by decide)).trans zero]
    obtain ⟨t,exec,keys,tag,link,prev,here,flag_,fr,keep⟩ := mark_row u data hit nil_
    have eq : data.id=stored.id := Word.ptr.inj (data.port.symm.trans (pointer.trans stored.port))
    rw [eq] at tag link fr
    have preserved : Preserved h t.heap base := by
      refine ⟨keys.trans old.keys,?_⟩
      intro i f m
      have off : i≠stored.id ∨ (f≠6 ∧ f≠8) := m.imp_left fun mem e => fresh (e ▸ mem)
      exact (fr _ _ off).trans (old.read _ _ (m.imp_left Finset.mem_insert_of_mem))
    refine ⟨t,?_,preserved,?_,prev,flag_,fun i low => (keep i low).trans (regs i low)⟩
    · intro v k m run
      have step := Routine.while_step go (markRow.sound 5 exec).1 run
      have us : u.size=s.size := congrArg Finset.card (old.keys.trans (congrArg Finmap.keys initial.symm))
      have ts : t.size=u.size := congrArg Finset.card keys
      have cost : markRow.cost≤30 := by decide
      apply (call _ _ _ step).mono
      · rw [List.length_cons];omega
      omega
    rw [here,pointer]
    exact .step left right (stored.retain preserved) fresh tag link
      (out.frame (Finset.mem_insert_self ..) fr keys)

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

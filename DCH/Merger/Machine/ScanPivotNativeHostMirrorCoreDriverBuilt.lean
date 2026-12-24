module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverSelected
import Mathlib.Tactic

/-! Pay for the feed, layout, search and station write from one source segment and its recorded query. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

open Historical Ordinary
variable {T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd X T G}
  {ps : PayloadState X} {call : PayloadQuery ps p q} {ix : Ordinary.Index}
  {spent : ℕ} {old : Ptr → Bool × Bool} {s t : Mem}

variable {root cursor : Word} {base : Finset ℕ} {fee node : ℕ}



open EqualityIndex.Pivot.Shared.Incremental
variable {l r : PointCertificate X T G} {table : CandidateTable X}
  {arc : Archived table (.selected l) (.selected r)}
local notation "initial_" => (Ordinary.close (Ordinary.startIndex xs))

/-- One ordinary station is built from its physical window and the two
exit sample ports. Both construction outputs and the initial suspension
are included in the clock and in the space bound. -/
inductive Build (xs : List ℕ) : Mem → Mem → ℕ → ℕ → ℕ → Prop
  | start {s t : Mem} {k ix root fee n}
      (endpoints : Shadow.Tips s xs)
      (put : Install s.heap xs k ix root fee)
      (run : seedStation.Runs (deliver s k root xs.length) t (1000*n+24) (k.keys.card+1)) :
    Build xs s t (fee+(1000*n+24)) (k.keys.card+1) n

theorem build_selected
    (win : Direct.Junction.Window s.heap loc arc.saved.rows xs)
    (init : Initial arc m) (args : InputsAt s xs (some l.right) (some r.left))
    (arg : s.reg 136=.ptr node) (live : node∈s.heap.keys) :
    ∃t out n u fee peak k,Build xs s t fee peak n ∧
      Physical.Extends s.heap k ∧ Placed k t.heap node ∧
      Resident t.heap s.heap.keys xs node (.selected l) (.selected r) arc.saved out u ∧
      Ordinary.Start k loc xs arc (.ordinary out) n (credit out u (numericToken arc.saved)) ∧
      (∀j : Reg,j.val<132 → t.reg j=s.reg j) ∧
      fee+1000*credit out u (numericToken arc.saved)≤103000*xs.length+20000000*m+4024 ∧
      t.size=peak ∧ peak≤s.size+4*xs.length+1 := by
  obtain ⟨k,root,fee,⟨i⟩,time,space⟩ := install_closed win.segment
  have keep := i.nodes.run.keeps
  let a := deliver s k root xs.length
  have stay (j : Reg) (lo : j≠132) (hi : j≠140) : a.reg j=s.reg j :=
    (Function.update_of_ne lo ..).trans (Function.update_of_ne hi ..)
  have input : InputsAt a xs (some l.right) (some r.left) :=
    ⟨⟨args.tips.1,args.tips.2.1,args.tips.2.2.1,args.tips.2.2.2⟩,Beam.exit_grows (grow keep) args.red_,
      Beam.exit_grows (grow keep) args.blue_,args.one⟩
  have port : a.reg 140=root := by simp [a,deliver,mountRoot,Store.put]
  have count : a.reg 132=.scalar xs.length := by simp [a,deliver,Store.put]
  obtain ⟨t,out,n,u,run,ch,res,start,safe_,cost⟩ :=
    Install.selected (s:=a) i win init (Physical.Extends.refl _) port input
      ((stay _ (by decide) (by decide)).trans arg) live count
  have previous : 1000*n+24+1000*credit out u (numericToken arc.saved)≤
        1000*Dynamic.bank (growTower xs).1+20000000*m+24 := cost
  refine ⟨t,out,n,u,_,_,k,.start args.tips i run,keep,ch,res,start,?_,by omega,ch.size,?_⟩
  · intro j lt
    exact (safe_ j lt).trans (stay j (by rintro rfl;exact (lt_irrefl _ lt))
      (by rintro rfl;exact (by decide : ¬(140:Reg).val<132) lt))
  change k.keys.card+1≤s.heap.keys.card+4*xs.length+1
  omega

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

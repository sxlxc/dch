module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverPlaced
import Mathlib.Tactic

/-! Execute the initial pause and leave its search state at the left station. -/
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



theorem Placed.exits (ch : Placed h k node) (e : exitSample h w red) : exitSample k w red := by
  cases red with
  | none => exact e
  | some p =>
    obtain ⟨i,ptr,v,ok,x,y,d⟩ := e
    have live := Retained.read_live x
    exact ⟨i,ptr,v,ok,(ch.frame _ live _ (.inr (by decide))).trans x,
      (ch.frame _ live _ (.inr (by decide))).trans y,(ch.frame _ live _ (.inr (by decide))).trans d⟩

/-- All state for restarting the ordinary search is reachable from the station.
The frame records which nodes came from the splitter allocation. -/
structure Resident (h : Storage) (base : Finset ℕ) (xs : List ℕ) (node : ℕ)
    (p q : SiteEnd X T G) (ps : PayloadState X) (ix : Ordinary.Index) (spent : ℕ) : Prop where
  loaded : Loaded xs ix spent (numericToken ps)
  parked : ∃old_ root body,Slot h node ix root body ∧ Parked old_ base xs ix root body ∧
    Frame base old_ h
  restart : ∃left right,Snapshot h node left right xs.length ∧
    exitSample h left p.redExit ∧ exitSample h right q.blueExit
  extra : ∀i,read h node 8=some (.ptr i) → i∉base

def remember : Code := assign (.copy 140 133)
def seedStation : Routine R F := .seq 5 (remember.code 5) (.seq 5 beginQuery putStation)

theorem Install.seed (i : Install h xs k ix root fee) (win : Direct.Junction.Window h loc sl xs)
    (ex : Physical.Extends k s.heap) (port : s.reg 140=root)
    (args : InputsAt s xs p.redExit q.blueExit) (arg : s.reg 136=.ptr node)
    (live : node∈h.keys) (count : s.reg 132=.scalar xs.length)
    {f : PayloadQuery (.fresh sl) p q} (v : PayloadPause f) :
    ∃t out n u,seedStation.Runs s t (1000*n+24) (s.size+1) ∧
      Placed s.heap t.heap node ∧ Resident t.heap h.keys xs node p q v.saved out u ∧
      Pause s.heap xs Ordinary.all ix v out n ∧
      (∀j : Reg,j.val<132 → t.reg j=s.reg j) ∧
      1000*n+24+1000*credit out u (numericToken v.saved)≤
        1000*Dynamic.bank ix.tree+20000000*f.answer.2+24 := by
  let r := s.put 133 (s.reg 140)
  have cp : remember.exec s=some r := rfl
  have stay (j : Reg) (off : j≠133) : r.reg j=s.reg j := Function.update_of_ne off ..
  have input : InputsAt r xs p.redExit q.blueExit := by
    exact ⟨⟨(stay _ (by decide)).trans args.tips.1,(stay _ (by decide)).trans args.tips.2.1,
      (stay _ (by decide)).trans args.tips.2.2.1,(stay _ (by decide)).trans args.tips.2.2.2⟩,
      by rw [stay _ (by decide)];exact args.red_,by rw [stay _ (by decide)];exact args.blue_,
      (stay _ (by decide)).trans args.one⟩
  obtain ⟨a,out,n,u,run,same,park,low,walk,ready,paid⟩ :=
    i.saved (s:=r) win ex ((stay _ (by decide)).trans port) input v
  have here : node∈a.heap.keys := by
    rw [same.heap]
    exact (grow (i.nodes.run.keeps.trans ex)).1 live
  have high : a.reg 133=root := (same.regs _ (by decide)).trans (by simp [r,Store.put,port])
  obtain ⟨t,save,ch,slot,snap,kept⟩ := putStation_runs
    ((same.regs _ (by decide)).trans ((stay _ (by decide)).trans arg)) here high low rfl
    ((same.regs _ (by decide)).trans ((stay _ (by decide)).trans count))
  have post := input.keep same
  have res : Resident t.heap h.keys xs node p q v.saved out u :=
    ⟨ready,⟨_,_,_,slot,park,ch.privateRows live⟩,⟨_,_,snap,ch.exits post.red_,ch.exits post.blue_⟩,fun j e m => ch.away j e (by rw [same.heap];exact (i.nodes.run.keeps.trans ex).keys m)⟩
  have both := Routine.seq_runs 5 (remember.sound 5 cp).1 (Routine.seq_runs 5 run save)
  have size : a.size=s.size := congrArg (fun h => h.keys.card) same.heap
  have cost : remember.cost=1 := rfl
  rw [same.heap] at ch
  refine ⟨t,out,n,u,both.mono (by omega) (by rw [size,show r.size=s.size from rfl];omega),
    ch,res,walk,?_,by omega⟩
  intro j lt
  exact (kept j (by rintro rfl;exact (by decide : ¬(183:Reg).val<132) lt)).trans ((same.regs j (.inl (by omega))).trans (stay _ (by rintro rfl;exact (by decide : ¬(133:Reg).val<132) lt)))

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

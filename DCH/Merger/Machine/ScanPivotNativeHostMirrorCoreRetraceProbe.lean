module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceBits
import Mathlib.Tactic

/-! The physical replay probes the pair j and j+1 from the selected snapshot. Slot 26 distinguishes the four actions. Slot 27 is a rank only after a hit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Retrace
open Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic ProtectedSearch Replay

variable {a b c d : Bank} {x y : ℝ} {n k m j lo hi u z : ℕ}
variable {P Q : Routine R F} {i l : Slot}

variable {first : Bool} {read prev now : Bits}

def Verdict (b : Bank) : ProtectedSearch.Action → Prop
  | .found j => b 26=2 ∧ b 27=j
  | .suspend => b 26=1
  | .left => b 26= -1
  | .right => b 26=0

def hit (i : Slot) := mv i 27 ▷ₛ lit 26 2

def resolve : Line :=
  test 11 31
    (test 11 34 (lit 26 1) (test 11 33 (lit 26 0) (hit 26)))
    (test 11 32 (test 11 34 (lit 26 (-1)) (test 11 33 (lit 26 (-1)) (hit 26))) (hit 25))

theorem resolved (h : Units a) (at_ : a 25=j) (near : a 26=↑(j+1))
    (l : a 31=bit (read j).1) (r : a 32=bit (read j).2)
    (l' : a 33=bit (read (j+1)).1) (r' : a 34=bit (read (j+1)).2) :
    Verdict (resolve.act a) (ProtectedSearch.probe read j) := by
  unfold ProtectedSearch.probe
  generalize e : read j=v at l r ⊢
  generalize eq : read (j+1)=w at l' r' ⊢
  obtain ⟨l₀,r₀⟩ := v
  obtain ⟨l₁,r₁⟩ := w
  cases l₀ <;> cases r₀ <;> cases l₁ <;> cases r₁ <;>
    norm_num [Verdict,resolve,test,h.zero,l,r,l',r',bit,hit,mv,lit,chain,at_,near]

def marks (first : Bool) : Line := inspectAt first 25 31 32 ▷ₛ
  ar .add 25 12 26 ▷ₛ inspectAt first 26 33 34

theorem marked (h : Units a) (ok : Snapshot a first read) (val : a 25=j) :
    Verdict (resolve.act ((marks first).act a)) (ProtectedSearch.probe read j) := by
  let b := (inspectAt first 25 31 32).act a
  let c := (ar .add 25 12 26).act b
  have keep : Kept a b 31 :=
    (inspectAt first 25 31 32).kept _ (by cases first <;> decide)
  have l : Kept a c 26 := (keep.lower (by decide)).trans
    ((ar .add 25 12 26).kept b (by decide))
  have after := (inspectAt first 26 33 34).kept c (by cases first <;> decide : 33≤_)
  have next : c 26=↑(j+1) := by
    change b 25+b 12=↑(j+1)
    rw [keep 25 (by decide),keep 12 (by decide),val,h.one,Nat.cast_add,Nat.cast_one]
  obtain ⟨u,v⟩ := inspect_marks (p:=31) (q:=32) ok val (by decide) (by decide) (by decide)
  obtain ⟨x,y⟩ := inspect_marks (p:=33) (q:=34) (ok.keep (l.lower (by decide))) next
    (by decide) (by decide) (by decide)
  exact resolved (h.keep (l.trans (after.lower (by decide))) (by decide))
    ((after 25 (by decide)).trans ((l 25 (by decide)).trans val)) ((after 26 (by decide)).trans next)
    ((after 31 (by decide)).trans (show c 31=bit (read j).1 from u))
    ((after 32 (by decide)).trans (show c 32=bit (read j).2 from v)) x y

def ask (first : Bool) : Line := marks first ▷ₛ resolve

theorem ask_kept (a : Bank) (first : Bool) : Kept a ((ask first).act a) 26 :=
  (ask first).kept a (by cases first <;> decide)

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

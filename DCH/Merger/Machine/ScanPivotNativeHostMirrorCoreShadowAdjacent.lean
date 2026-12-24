module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShadowDecision
import Mathlib.Tactic

/-! One native testPair. Both color computations read real payloads or sentinels. The second input follows by the threaded successor, independent of pointer numbering. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Shadow
open HullScan EqualityIndex Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree

def retain : Code := .seq (assign (.copy 146 143)) <|
    .seq (assign (.copy 160 144)) (assign (.copy 147 145))

def adjacent : Code := .seq colors <| .seq retain <| .seq (step false) <| .seq colors vote

def result (h : Storage) (xs : List ℕ) (red blue : Option Point) (a : Ptr) :=
  testPair (Direct.Junction.evaluate h red blue) (a,move h xs false a)

theorem adjacent_exec (s : Mem) {red blue} (win : Direct.Junction.Window s.heap loc sl xs)
    (at_ : member xs a) (ptr : s.reg 147=encode a) (tips : Tips s xs)
    (left : exitSample s.heap (s.reg 148) red) (right : exitSample s.heap (s.reg 149) blue) :
    ∃t,adjacent.exec s=some t ∧ t.heap=s.heap ∧ t.reg 147=decision (result s.heap xs red blue a) ∧
      ∀j : Reg,j.val<143 ∨ j=148 ∨ j=149 → t.reg j=s.reg j := by
  obtain ⟨u,one,h,c,d,held⟩ := colors_exec s (readable win at_) ptr left right tips.2.2.1 tips.2.2.2
  let v := ((u.put 143 (u.reg 146)).put 144 (u.reg 160)).put 145 (u.reg 147)
  have two : retain.exec u=some v := rfl
  have same : v.heap=s.heap := h
  have pin (j : Reg) (m : j.val<143 ∨ j=147 ∨ j=148 ∨ j=149) : v.reg j=s.reg j := by
    have diff (k : Reg) (k' : 143≤k.val ∧ k.val≤146) : j≠k := by
      rintro rfl
      rcases m with m|rfl|rfl|rfl <;> first | omega | contradiction
    simp [v,Store.put,diff 143 (by decide),diff 144 (by decide),diff 145 (by decide)]
    exact held _ (by rcases m with m|rfl|rfl|rfl <;> first | decide | omega) (diff _ (by decide))
  have tips' : Tips v xs := ⟨(pin _ (by decide)).trans tips.1,(pin _ (by decide)).trans tips.2.1,
    (pin _ (by decide)).trans tips.2.2.1,(pin _ (by decide)).trans tips.2.2.2⟩
  obtain ⟨three,next⟩ := step_exec v false (same ▸ win.segment) at_ ((pin _ (by decide)).trans ptr) tips'
  let q := move v.heap xs false a
  let w := v.put 147 (encode q)
  have fresh : w.heap=s.heap := same
  have stay (j : Reg) (m : j.val<143 ∨ j=148 ∨ j=149) : w.reg j=s.reg j := by
    have ne : j≠147 := fun e => by subst j;contradiction
    exact (Function.update_of_ne ne ..).trans (pin _ (m.imp_right Or.inr))
  obtain ⟨z,four,g,c',d',keep⟩ := colors_exec w (readable (fresh ▸ win) next) rfl
    (red:=red) (blue:=blue) (by rw [fresh,stay 148 (by decide)];exact left)
    (by rw [fresh,stay 149 (by decide)];exact right)
    ((stay _ (by decide)).trans tips.2.2.1) ((stay _ (by decide)).trans tips.2.2.2)
  have old : z.reg 145=encode a := (keep _ (by decide) (by decide)).trans
    ((held 147 (by decide) (by decide)).trans ptr)
  have new_ : z.reg 147=encode q := keep _ (by decide) (by decide)
  have five := vote_exec z old new_ (a:=Direct.Junction.evaluate s.heap red blue a)
    (b:=Direct.Junction.evaluate w.heap red blue q) ((keep 143 (by decide) (by decide)).trans c)
    ((keep 144 (by decide) (by decide)).trans d) c' d'
    ((keep _ (by decide) (by decide)).trans ((stay _ (by decide)).trans tips.2.2.2))
  change (step false).exec v=some w at three
  refine ⟨z.put 147 (decision (choice a q (Direct.Junction.evaluate s.heap red blue a) (Direct.Junction.evaluate w.heap red blue q))),by simp only [adjacent,Script.exec,one,two,three,four,five,Option.bind_some],g.trans fresh,?_,?_⟩
  · simp only [Store.put,Function.update_self,fresh,q,same]
    rfl
  intro j m
  have diff (k : Reg) (k' : 146≤k.val ∧ k.val≤147) : j≠k := by
    rintro rfl
    rcases m with m|rfl|rfl <;> first | omega | contradiction
  exact (Function.update_of_ne (diff 147 (by decide)) ..).trans
    ((keep _ (by rcases m with m|rfl|rfl <;> first | decide | omega) (diff _ (by decide))).trans (stay _ m))

end Shadow

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

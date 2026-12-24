module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverBranches
import Mathlib.Tactic

/-! Finite program dispatch for all ordinary search fingers. The read fields are exactly those specified by the stored shape, with no access to a rank. -/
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

variable {s t v : Mem} {f : Active} {z : Signal Ptr}
local notation "way" => (tape s.heap xs.head? xs.getLast?)
local notation "goal_" => (Direct.Junction.evaluate s.heap red blue)

def command (tag : ℝ) : Code :=
  if tag=0 then descend 2 else if tag=1 then fork true else if tag=2 then fork false else expand

def select : Code := .branch (.equal 141 19) (descend 2) <|
  .branch (.equal 141 142) (fork true) <| .branch (.equal 141 143) (fork false) expand

def dispatch : Code := .branch (.equal 140 5) terminal <|
  .seq (load 140 0 141) <| .seq (set 143 2) select

theorem nonempty {i : ℕ} {tag : ℝ}
    (args : InputsAt s xs red blue) (ptr : s.reg 140=.ptr i) (readTag : read s.heap i 0=some (.scalar tag))
    (run : ∀t : Mem,Still s t → Responds t xs (command tag) z) : Responds s xs dispatch z := by
  let u := s.put 141 (.scalar tag)
  let w := u.put 143 (.scalar 2)
  have rd : (load 140 0 141 : Code).exec s=some u := read_exec ptr readTag
  have tag2 : (set 143 2 : Code).exec u=some w := rfl
  have step : Still u w := by
    refine ⟨⟨rfl,fun j m => Function.update_of_ne ?_ ..⟩,rfl,rfl⟩
    intro eq
    subst j
    exact (by decide : ¬safe 143) m
  have same := (Still.put s (.scalar tag)).trans step
  obtain ⟨t,hit,output⟩ := run w same
  have active : (Comparison.equal 140 5).target s=some false := by
    simp [Comparison.target,ptr,args.tips.2.2.1]
  have x : w.reg 141=.scalar tag := rfl
  have y : w.reg 143=.scalar 2 := rfl
  have eq : select.exec w=(command tag).exec w := by
    have zero := (same.regs 19 (by decide)).trans args.tips.2.2.2
    have one := (same.regs 142 (by decide)).trans args.one
    unfold command
    split_ifs <;> simp_all only [select,Script.exec,Comparison.target,Word.scalar.injEq,
      decide_eq_true_eq,Option.bind_some,↓reduceIte]
  exact ⟨t,by simp only [dispatch,Script.exec,active,Option.bind_some,Bool.false_eq_true,↓reduceIte,rd,tag2,eq,hit],
    output.start same⟩

theorem dispatch_exec (win : Direct.Junction.Window s.heap loc sl xs) (args : InputsAt s xs red blue)
    (state : At s xs f) :
    Responds s xs dispatch (Dynamic.choose way goal_ f.base f.body) := by
  obtain ⟨a,b⟩ := f
  rw [←apply_shape]
  obtain ⟨base,mem,stored⟩ := state
  change Stored s.heap xs b (s.reg 140) at stored
  generalize eq : s.reg 140=w at stored
  cases stored with
  | terminal kind =>
    rw [kind]
    obtain ⟨v,run,ok⟩ := terminal_exec win args eq base mem
    exact ⟨v,by simp [dispatch,Script.exec,Comparison.target,eq,args.tips.2.2.1,run],ok⟩
  | jump kind tag child ready =>
    rw [kind,applyShape]
    refine nonempty args eq tag ?_
    intro t st
    rw [command,ite_eq_left rfl]
    exact descend_exec 2 (st.body.trans eq) (st.heap ▸ child) (st.base.trans base) mem (st.heap ▸ ready)
  | @fork b before p l r i u v kind valid tag pivot left right one two =>
    rw [kind]
    refine nonempty args eq tag ?_
    intro t st
    have go := fork_exec (s:=t) (st.heap ▸ win) (args.keep st.toSame) (st.body.trans eq)
      (st.base.trans base) mem valid (st.heap ▸ pivot) (st.heap ▸ left) (st.heap ▸ right)
      (st.heap ▸ one) (st.heap ▸ two) before
    rw [st.heap] at go
    cases before <;> norm_num [command] <;> exact go
  | expand kind lo hi tag low high left center right one two three =>
    rw [kind]
    refine nonempty args eq tag ?_
    intro t st
    have go := expand_exec (s:=t) (st.heap ▸ win) (args.keep st.toSame) (st.body.trans eq)
      (st.base.trans base) mem lo hi (st.heap ▸ low) (st.heap ▸ high) (st.heap ▸ left)
      (st.heap ▸ center) (st.heap ▸ right) (st.heap ▸ one) (st.heap ▸ two) (st.heap ▸ three)
    rw [st.heap] at go
    norm_num [command]
    exact go

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

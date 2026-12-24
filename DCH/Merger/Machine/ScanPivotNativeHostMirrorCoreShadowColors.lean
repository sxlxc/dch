module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShadowDecode
import Mathlib.Tactic

/-! Combined red and blue splitter test. The only input registers are a cell or sentinel and the two optional ray exits. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Shadow
open HullScan EqualityIndex Direct.Junction
def pair : Code := .seq (ray false) <| .seq (assign (.copy 160 146)) (ray true)

theorem pair_exec (s : Mem) {i row red blue} (stored : decode s.heap i=some row)
    (ptr : s.reg 147=.ptr i) (left : exitSample s.heap (s.reg 148) red)
    (right : exitSample s.heap (s.reg 149) blue)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t,pair.exec s=some t ∧ t.heap=s.heap ∧ t.reg 146=bit (color row red blue).1 ∧
      t.reg 160=bit (color row red blue).2 ∧ ∀j : Reg,j.val<150 → j≠146 → t.reg j=s.reg j := by
  obtain ⟨p,l,r,pay,lo,hi,rfl⟩ := unpack stored
  obtain ⟨u,one,h,k,held⟩ := ray_exec s false ptr pay hi left nil_ zero
  let v := u.put 146 (u.reg 160)
  have two : (assign (.copy 160 146) : Code).exec u=some v := rfl
  have keep (j : Reg) (low : j.val<150) (diff : j≠146) : v.reg j=s.reg j :=
    (Function.update_of_ne diff ..).trans (held _ low)
  have same : v.heap=s.heap := h
  have high : exitSample v.heap (v.reg (contact true)) blue := by
    rw [same,keep _ (by decide) (by decide)]
    exact right
  obtain ⟨t,three,g,w,rest⟩ := ray_exec v true ((keep _ (by decide) (by decide)).trans ptr)
    (same ▸ pay) (same ▸ lo) high ((keep _ (by decide) (by decide)).trans nil_)
    ((keep _ (by decide) (by decide)).trans zero)
  rw [bits]
  exact ⟨t,by simp only [pair,Script.exec,one,two,three,Option.bind_some],g.trans same,
    (rest 146 (by decide)).trans k,w,fun j low ne => (rest _ low).trans (keep j low ne)⟩

def encode : Ptr → Word
  | .start => .nil
  | .high => .scalar 0
  | .cell i => .ptr i

def ready (h : Storage) : Ptr → Prop
  | .cell i => ∃row,decode h i=some row
  | _ => True

def colors : Code := .branch (.equal 147 5) (.seq (set 146 1) (set 160 0))
  (.branch (.equal 147 19) (.seq (set 146 0) (set 160 1)) pair)

theorem colors_exec (s : Mem) {a red blue} (stored : ready s.heap a)
    (ptr : s.reg 147=encode a) (left : exitSample s.heap (s.reg 148) red)
    (right : exitSample s.heap (s.reg 149) blue)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t,colors.exec s=some t ∧ t.heap=s.heap ∧ t.reg 146=bit (Direct.Junction.evaluate s.heap red blue a).1 ∧
      t.reg 160=bit (Direct.Junction.evaluate s.heap red blue a).2 ∧
      ∀j : Reg,j.val<150 → j≠146 → t.reg j=s.reg j := by
  cases a with
  | start =>
    refine ⟨(s.put 146 (.scalar 1)).put 160 (.scalar 0),?_,rfl,rfl,rfl,?_⟩
    · simp [colors,Script.exec,Comparison.target,ptr,encode,nil_,BridgeCode.set,assign,Atom.exec,Assignment.eval]
    intro j low ne
    simp [Store.put,ne,show j≠160 from by intro eq;subst j;contradiction]
  | high =>
    refine ⟨(s.put 146 (.scalar 0)).put 160 (.scalar 1),?_,rfl,rfl,rfl,?_⟩
    · simp [colors,Script.exec,Comparison.target,ptr,encode,nil_,zero,BridgeCode.set,assign,Atom.exec,Assignment.eval]
    intro j low ne
    simp [Store.put,ne,show j≠160 from by intro eq;subst j;contradiction]
  | cell i =>
    obtain ⟨row,hit⟩ := stored
    obtain ⟨t,run,h,x,y,rest⟩ := pair_exec s hit ptr left right nil_ zero
    simp only [Direct.Junction.evaluate,hit,Option.map_some,Option.getD_some]
    exact ⟨t,by simp [colors,Script.exec,Comparison.target,ptr,encode,nil_,zero,run],h,x,y,rest⟩

end Shadow

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

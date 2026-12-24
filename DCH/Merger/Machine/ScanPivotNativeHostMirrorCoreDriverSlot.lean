module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverSave
import Mathlib.Tactic

/-! Write the splitter root, cursor base and paused body into the unused left station fields, in five machine steps. -/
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

def archive : Code :=
  .seq (putField 136 1 133) (.seq (putField 136 6 139) (putField 136 7 140))

def reload : Code := .seq (load 136 6 139) (load 136 7 140)

structure Slot (h : Storage) (node : ℕ) (ix : Ordinary.Index) (root cursor : Word) : Prop where
  start : read h node 1=some root
  base : read h node 6=some (encode ix.finger.base)
  body : read h node 7=some cursor

structure Stamp (h k : Storage) (node : ℕ) : Prop where
  keys : k.keys=h.keys
  same : ∀i f,i≠node ∨ (f≠1 ∧ f≠6 ∧ f≠7) → read k i f=read h i f

theorem archive_exec (src : s.reg 136=.ptr node) (live : node∈s.heap.keys)
    (head : s.reg 133=root) (low : s.reg 139=encode ix.finger.base) (body : s.reg 140=cursor) :
    ∃t,(archive.code 5).Runs s t 5 s.size ∧ t.reg=s.reg ∧ Stamp s.heap t.heap node ∧
      Slot t.heap node ix root cursor := by
  let x : Mem := {s with heap:=setField s.heap node 1 (s.reg 133)}
  let y : Mem := {s with heap:=setField x.heap node 6 (s.reg 139)}
  let z : Mem := {s with heap:=setField y.heap node 7 (s.reg 140)}
  have hx : node∈x.heap.keys := by simp [x,set_keys,live]
  have hy : node∈y.heap.keys := by simp [y,set_keys,hx]
  have run : archive.exec s=some z := by
    have a : (putField 136 1 133).exec s=some x := putField_exec src live
    have b : (putField 136 6 139).exec x=some y := putField_exec src hx
    have c : (putField 136 7 140).exec y=some z := putField_exec src hy
    simp only [archive,Script.exec,a,Option.bind_some,b,c]
  have keys : z.heap.keys=s.heap.keys := by simp [z,y,x,set_keys]
  have reads (i f) : read z.heap i f=
      if i=node ∧ f=7 then some (s.reg 140) else
      if i=node ∧ f=6 then some (s.reg 139) else
      if i=node ∧ f=1 then some (s.reg 133) else read s.heap i f := by
    change read (setField y.heap node 7 (s.reg 140)) _ _=_
    rw [set_read hy,set_read hx,set_read live]
  refine ⟨z,(archive.sound 5 run).1,rfl,⟨keys,?_⟩,?_,?_,?_⟩
  · intro i f off
    rw [reads]
    rcases off with ne|⟨x,y,z⟩
    · simp [ne]
    simp [x,y,z]
  · simp [reads,head]
  · simp [reads,low]
  simp [reads,body]

theorem Stamp.frame (st : Stamp h k node) (m : node∈base) : Frame base h k := by
  intro i _ fresh f w r
  rw [st.same i f (.inl (fun eq => fresh (eq.symm ▸ m)))]
  exact r

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

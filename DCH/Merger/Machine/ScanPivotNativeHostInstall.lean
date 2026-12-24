module

public import DCH.Merger.Machine.ScanPivotNativeHostEnds
import Mathlib.Tactic

/-! Both guard addresses are read and installed by a fixed finite pointer program. There is no scratch heap or table allocation. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Port.Host
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {tick : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
variable {name : Point → ℕ} {stop head_ : ℕ}

open PaperReplace PaperReplace.Direct
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {ρ : ℕ → ℕ} {key : Point → ℕ}
local notation "src_" => (c.outer.pad I)
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "pad_" => (c.inner.pad v₀.core.raw.inputs)
local notation "heap_" => (v₀.core.raw.store.source.heap)
local notation "ref_" => (address c v₀ I)
local notation "link_" => (ρ ∘ address c v₀ I)
local notation "before_" => (c.outer.inner.left)
local notation "after_" => (c.outer.inner.right)

variable {endA endB prev cur : Word}

namespace Zip
variable {f : File}

local notation "end_" => (rimStop c d)
local notation "rim_" => (rimSide c d)
local notation "peer_" => (ρ ∘ peer c v₀ d)
local notation "base_" => (ρ ∘ source c v₀ d)
local notation "shell_" => (shell w.heap d loc)
local notation "file_" => (File.mk shell_ peer_ base_ loc link_)

local notation "codeNext_" => (out.state.core.raw.store.source.heap)
local notation "next_" => (address c out.state (I.replace d p L))
local notation "oldLink_" => (ρ ∘ address c v₀ I)
local notation "newLink_" => (ρ ∘ address c out.state (I.replace d p L))
local notation "freshName_" => (Tie.Book.extend v₀.book.next name (I.report (I.replace d p L)))

variable {raw : CallResult (Bordered.State c.inner)}
local notation "raw_" => Operations.replace (Bordered.ops c.inner) v₀.core.raw d (ref_ p) (L.map (c.code.cell ∅ d))

variable {P₀ : Routine 10 9} {K work peak : ℕ} {m₀ : Local}

def get (u : Fin 9) (j : Fin 10) : Small :=
  .seq (load 6 u j) (.seq (load j u j) (.seq (load j u j) (.seq (load j u j) (load j 2 j))))

theorem get_exec {z x : ℕ} {f : Fin 9} {dst : Fin 10}
    (head_ : s.reg 6=.ptr i) (links : Four s.heap i f x)
    (value : FingerTree.Code.read s.heap x 2=some (.ptr z)) :
    (get f dst).exec s=some (s.put dst (.ptr z)) := by
  obtain ⟨a,b,c,ha,hb,hc,hd⟩ := links
  let u := s.put dst (.ptr a)
  let v := u.put dst (.ptr b)
  let w := v.put dst (.ptr c)
  let t := w.put dst (.ptr x)
  have one : (load 6 f dst).exec s=some u := load_exec head_ ha
  have two : (load dst f dst).exec u=some v :=
    load_exec (s:=u) (i:=a) (by simp [u,PointerMachine.Store.put]) hb
  have three : (load dst f dst).exec v=some w :=
    load_exec (s:=v) (i:=b) (by simp [v,PointerMachine.Store.put]) hc
  have four : (load dst f dst).exec w=some t :=
    load_exec (s:=w) (i:=c) (by simp [w,PointerMachine.Store.put]) hd
  have five : (load dst 2 dst).exec t=some (t.put dst (.ptr z)) :=
    load_exec (s:=t) (i:=x) (by simp [t,PointerMachine.Store.put]) value
  simp only [get,Script.exec,one,two,three,four,five,Option.bind_some]
  simp [t,w,v,u,PointerMachine.Store.put]

def install : Small := .seq (get 1 4) (.seq (get 8 5)
  (.seq (.atom (.write 9 1 4)) (.atom (.write 9 7 5))))

structure Installed (h k : Storage) (dir head_ stop : ℕ) : Prop where
  keys : k.keys=h.keys
  bounds : Bounds k dir head_ stop
  outside : ∀i,i≠dir → k.lookup i=h.lookup i
  kept : ∀u : Fin 9,u≠1 → u≠7 → FingerTree.Code.read k dir u=FingerTree.Code.read h dir u

theorem install_exec (ends : Ends s.heap i head_ stop) (at_ : s.reg 6=.ptr i)
    (root : s.reg 9=.ptr dir) (live : dir∈s.heap.keys) :
    ∃t,install.exec s=some t ∧ t.reg 9=.ptr dir ∧ Installed s.heap t.heap dir head_ stop := by
  obtain ⟨⟨a,fst,r₁⟩,⟨b,snd,r₂⟩⟩ := ends
  let x := s.put 4 (.ptr head_)
  let y := x.put 5 (.ptr stop)
  let z : Local := {y with heap:=setField s.heap dir 1 (.ptr head_)}
  let t : Local := {y with heap:=setField z.heap dir 7 (.ptr stop)}
  have one : (get 1 4).exec s=some x := get_exec at_ fst r₁
  have two : (get 8 5).exec x=some y := get_exec (s:=x) at_ snd r₂
  have three : (.atom (.write 9 1 4) : Small).exec y=some z :=
    store (field:=1) (s:=y) (r:=9) (j:=4) root live
  have key : dir∈z.heap.keys := by change _∈(setField _ _ _ _).keys;rw [set_keys];exact live
  have four : (.atom (.write 9 7 5) : Small).exec z=some t :=
    store (field:=7) (s:=z) (r:=9) (j:=5) root key
  have step : t.heap.keys=z.heap.keys := set_keys ..
  have clear (u : Fin 9) (hu : u≠7) : FingerTree.Code.read t.heap dir u=
      FingerTree.Code.read z.heap dir u := by simp [t,set_read key,hu]
  refine ⟨t,?_,root,step.trans (set_keys ..),⟨?_,?_⟩,?_,?_⟩
  · simp only [Script.exec] at three four
    simp only [install,Script.exec,one,two,three,four,Option.bind_some]
  · rw [clear _ (by decide)];simp [z,set_read live]
  · simp [t,set_read key]
  · intro j hj
    have same (h : Storage) (u : Fin 9) (v : Word) :
        (setField h dir u v).lookup j=h.lookup j := by
      unfold setField;split <;> simp [hj]
    simp [t,z,same]
  intro u hu hv
  rw [clear _ hv];simp [z,set_read live,hu]

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

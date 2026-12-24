module

public import DCH.Parametric.NavigationRoute
public import DCH.Parametric.BucketRepair
import Mathlib.Tactic

/-! Read-only historical comparisons for relocating lines across a split.
A call returns the exact sign and preserves the bucket controller's ports. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native.Historical
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open Sentinels.Symbolic.RecordKeys
open NavigationRoute (port src sign)
open Perturb.Sparse.Physical.Template Workspace Sentinels.Symbolic.RecordKeys.Physical
open PageKeyMachine (Width CutAt)
open scoped Classical
abbrev Mem := NavigationRoute.Mem
abbrev Code := NavigationRoute.Code
def position (l r : Fin 47) : Code := ops [.assignment (.copy (port l) (src 0)),.assignment (.copy (port r) (src 1))]
def compare (l r dst : Fin 47) := Routine.seq (port 46) ((position l r).code (port 46))
  (.seq (port 46) (NavigationCompare.cmp.bank 47) ((assign (.copy sign (port dst)) : Code).code (port 46)))

theorem compare_runs (s : Mem) (l r dst : Fin 47) {a b : Cut} {fb : Row} {tag : Point→ℕ} {u v}
    (good : fb.Valid tag) (va : ∀p∈a.origin,p.Valid tag) (vb : ∀p∈b.origin,p.Valid tag)
    (ha : CutAt (Arena.project s.heap) fb u a) (hb : CutAt (Arena.project s.heap) fb v b)
    (lp : s.reg (port l)=.ptr u) (rp : s.reg (port r)=.ptr v) :
    ∃t,(compare l r dst).Runs s t (NavigationCompare.clock+7) s.size ∧ t.heap=s.heap ∧
      t.reg (port dst)=.scalar (Perturb.Sparse.Physical.encode (test a b).ret) ∧
      ∀j,j≠dst → t.reg (port j)=s.reg (port j) := by
  let a' := (s.put (src 0) (s.reg (port l))).put (src 1) (s.reg (port r))
  have init : (position l r).exec s=some a' := by
    simp [position,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,a']
  have x : external (a'.base (K:=47)) 0=.ptr u := by
    change a'.reg (src 0)=_;simp [a',Store.put,Function.update_of_ne,lp]
  have y : external (a'.base (K:=47)) 1=.ptr v := by
    change a'.reg (src 1)=_;simp [a',Store.put,rp]
  obtain ⟨w,run,h,_,value⟩ := NavigationCompare.runs (a'.base (K:=47)) a b fb tag good va vb ha hb x y
  let m := w.extend (a'.extra (K:=47))
  have lift := NavigationCompare.cmp.bank_runs (a'.extra (K:=47)) run
  rw [Store.extend_base] at lift
  have vSign : m.reg sign=.scalar (Perturb.Sparse.Physical.encode (test a b).ret) := by
    simpa [m,sign,NavigationRoute.native,Store.extend] using value
  have keep (j : Fin 47) : m.reg (port j)=s.reg (port j) := by
    have saved : m.reg (port j)=a'.reg (port j) := by simp [m,port,Store.extend,Store.extra]
    rw [saved];simp [a',Store.put,Function.update_of_ne]
  have cp := ((assign (.copy sign (port dst)) : Code).sound (port 46) (s:=m) (t:=m.put (port dst) (m.reg sign)) rfl).1
  have full := Routine.seq_runs (port 46) ((position l r).sound (port 46) init).1 (Routine.seq_runs (port 46) lift cp)
  have size : m.size=s.size := congrArg (fun h => h.keys.card) h
  refine ⟨_,full.mono (by change 4+1+(_+1+1)≤_;omega) (by change max s.size (max s.size m.size)≤_;omega),h,(by simpa [Store.put] using vSign),?_⟩
  intro j ne;simp [Store.put,ne,keep]

end DCH.IntervalTree.BucketMemory.Native.Historical

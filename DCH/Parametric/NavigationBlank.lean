module

public import DCH.Parametric.NavigationReplay
import Mathlib.Tactic

/-! A blank allocator guard can be removed from a published navigation index.
Every row read by the index has a typed scalar or pointer field. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationBlank
open PointerMachine HeapFrame Arena BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Ref)
open PageKeyMachine (PointAt KeyAt CutAt)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

def Blank (h : Heap 4) (g : ℕ) := h.lookup g=some (fun _ => Word.nil)

private theorem keep {h : Heap 4} {g a r} (blank : Blank h g) (hit : h.lookup a=some r)
    (f : Fin 4) (typed : r f≠.nil) : (h.erase g).lookup a=some r := by
  have ne : a≠g := by
    rintro rfl
    exact typed (congrFun (Option.some.inj (hit.symm.trans blank)) f)
  exact (Finmap.lookup_erase_ne ne).trans hit

theorem project_erase (h : Rows 6) (g : ℕ) : Arena.project (h.erase g)=(Arena.project (F:=4) h).erase g := by
  apply Finmap.ext_lookup
  intro a
  by_cases eq : a=g
  · subst a;simp [Arena.project_lookup]
  · simp only [Arena.project_lookup,Finmap.lookup_erase_ne eq]

private theorem point {h g a x} (b : Blank h g) (v : PointAt h a x) : PointAt (h.erase g) a x := by
  obtain ⟨r,read,px,py,tag⟩ := v
  exact ⟨r,keep b read 0 (by rw [px];intro eq;cases eq),px,py,tag⟩

private theorem key {h g fb a x} (b : Blank h g) (v : KeyAt h fb a x) : KeyAt (h.erase g) fb a x := by
  obtain ⟨l,r,read,lp,rp⟩ := v
  exact ⟨l,r,keep b read 0 (by intro z;cases z),point b lp,point b rp⟩

private theorem cut {h g fb a x} (b : Blank h g) (v : CutAt h fb a x) : CutAt (h.erase g) fb a x := by
  obtain ⟨l,r,aux,read,lk,rk⟩ := v
  exact ⟨l,r,aux,keep b read 0 (by intro z;cases z),key b lk,key b rk⟩

private theorem numeric {α : Type} {addr : Child α→ℕ} {h g p a} (b : Blank h g) (v : Stored addr h p a) :
    Stored addr (h.erase g) p a := by
  induction v with
  | tip rd => exact .tip (keep b rd 2 (by intro z;cases z))
  | fork c val rd _ _ il ir => exact .fork c val (keep b rd 2 (by intro z;cases z)) il ir

private theorem reference {α : Type} {addr : α→ℕ} {h g p a} (b : Blank h g) (v : Ref addr h p a) :
    Ref addr (h.erase g) p a := by
  obtain ⟨l,r,root,rd,lo,hi,t⟩ := v.read
  exact ⟨l,r,root,keep b rd 0 (by intro z;cases z),keep b lo 0 (by intro z;cases z),
    keep b hi 0 (by intro z;cases z),numeric b t⟩

private theorem page {α : Type} {addr slot : α→ℕ} {fb tag h g p i d w} (b : Blank h g)
    (v : PageSeekMachine.Stored addr slot fb tag h p i d w) : PageSeekMachine.Stored addr slot fb tag (h.erase g) p i d w := by
  induction v with
  | tip rd raw valid ref => exact .tip (keep b rd 1 (by intro z;cases z)) (cut b raw) valid (reference b ref)
  | fork x valid rd ref _ _ il ir => exact .fork (cut b x) valid (keep b rd 1 (by intro z;cases z)) (reference b ref) il ir

private theorem held {h g a f i} (b : Blank h g) (v : HierarchySeekMachine.Held h a f (.ptr i)) :
    HierarchySeekMachine.Held (h.erase g) a f (.ptr i) := by
  obtain ⟨r,rd,ptr⟩ := v
  exact ⟨r,keep b rd f (by rw [ptr];intro eq;cases eq),ptr⟩

theorem sidecar {α : Type} {addr slot : α→ℕ} {fb tag h g store a l r} (b : Blank h g)
    (v : NavigationSidecar.At addr slot fb tag h store a l r) : NavigationSidecar.At addr slot fb tag (h.erase g) store a l r := by
  obtain ⟨i,d,w,read,t,lo,hi,aux,vl,vh⟩ := v.get
  exact ⟨i,d,w,keep b read 0 (by intro z;cases z),page b t,cut b lo,cut b hi,held b aux,vl,vh⟩

theorem bounds {α : Type} {addr slot : α→ℕ} {fb tag h g e} (b : Blank h g)
    (v : NavigationBuildMachine.Bounds addr slot fb tag h e) : NavigationBuildMachine.Bounds addr slot fb tag (h.erase g) e := by
  obtain ⟨base,m,hi,p,x,y,z,l,r,vl,vr⟩ := v.get
  refine ⟨?_,base,m,hi,held b p,held b x,held b y,held b z,cut b l,cut b r,vl,vr⟩
  intro j mem
  obtain ⟨row,i,rd,ptr,ref⟩ := v.indexed j mem
  exact ⟨row,i,keep b rd 3 (by rw [ptr];intro eq;cases eq),ptr,reference b ref⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationBlank

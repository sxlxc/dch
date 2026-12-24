module

public import DCH.Hull.ChartBucketPairMask
import Mathlib.Tactic

/-! Remove inactive bucket headers and incidence links from the read
footprints of both physical directories. Neither query direction will
depend on those rows after the first publication. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.PairPage
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open BTree.Addressed.DirectoryMachine (row)
open PageKeyMachine (KeyAt CutAt PointAt)
open PageEditMachine (Ref)
open HierarchySeekMachine (Held)
open scoped Classical

variable {h : Rows 4} {S : Finset ℕ} {i j k : ℕ} {z : Fin 4→Word}
variable {fb : Row} {tag : Point→ℕ} {α : Type} {addr slot : α→ℕ} {x : Key} {arg_ : Cut}

theorem Opaque.first (p : Opaque h S) (rd : h.lookup i=some z)
    {x} (tag : z 0=.scalar x) : (mask h S).lookup i=some z := by
  have out : i∉S := fun hit => (p _ hit _ rd x).1 tag
  rw [mask_lookup,ite_eq_right out,rd]

theorem Opaque.second (p : Opaque h S) (rd : h.lookup i=some z)
    {x} (tag : z 1=.scalar x) : (mask h S).lookup i=some z := by
  have out : i∉S := fun hit => (p _ hit _ rd x).2 tag
  rw [mask_lookup,ite_eq_right out,rd]

theorem Opaque.pt (p : Opaque h S) {pt} (v : PointAt h i pt) : PointAt (mask h S) i pt := by
  obtain ⟨z,rd,x,y,t⟩ := v
  exact ⟨z,p.first rd x,x,y,t⟩

theorem Opaque.key (p : Opaque h S) (v : KeyAt h fb i x) : KeyAt (mask h S) fb i x := by
  obtain ⟨l,r,rd,lo,hi⟩ := v
  exact ⟨l,r,p.first rd rfl,p.pt lo,p.pt hi⟩

theorem Opaque.cut (p : Opaque h S) (v : CutAt h fb i arg_) : CutAt (mask h S) fb i arg_ := by
  obtain ⟨l,r,w,rd,lo,hi⟩ := v
  exact ⟨l,r,w,p.first rd rfl,p.key lo,p.key hi⟩

theorem Opaque.hold (p : Opaque h S) (v : CutAt h fb i arg_) {w} (arg : Held h i 3 w) :
    Held (mask h S) i 3 w := by
  obtain ⟨l,r,u,rd,_⟩ := v
  obtain ⟨z,hit,tag⟩ := arg
  obtain rfl := Option.some.inj (hit.symm.trans rd)
  exact ⟨_,p.first rd rfl,tag⟩

theorem Plain.terminal (p : Plain h S) (rd : h.lookup i=some z)
    (tag : z 0=.nil) (ptr : z 2=.ptr j) : (mask h S).lookup i=some z := by
  have out : i∉S := by
    intro hit
    rcases p _ hit _ rd with ⟨_,_,empty⟩|⟨_,_,_,_,first,_⟩
    · cases empty.symm.trans ptr
    · cases first.symm.trans tag
  rw [mask_lookup,ite_eq_right out,rd]

theorem Plain.refer (p : Plain h S) (rd : h.lookup i=some z) (tag : z 0=.ptr j)
    {v x} (next : h.lookup j=some v) (num : v 0=.scalar x) : (mask h S).lookup i=some z := by
  have out : i∉S := by
    intro hit
    rcases p _ hit _ rd with ⟨empty,_⟩|⟨a,_,b,_,first,_,stored,ptr⟩
    · cases empty.symm.trans tag
    · obtain rfl := Word.ptr.inj (first.symm.trans tag)
      obtain rfl := Option.some.inj (stored.symm.trans next)
      cases ptr.symm.trans num
  rw [mask_lookup,ite_eq_right out,rd]

theorem Plain.query (p : Plain h S) {handle : BTree.Child α→ℕ} {t}
    (v : BTree.Addressed.DirectoryMachine.Stored handle h t i) :
    BTree.Addressed.DirectoryMachine.Stored handle (mask h S) t i := by
  induction v with
  | tip cell => exact .tip (p.terminal cell rfl rfl)
  | fork q value cell _ _ l r => exact .fork q value (p.opaque.first cell rfl) l r

theorem Plain.ref (p : Plain h S) {t} (v : Ref addr h t i) : Ref addr (mask h S) t i := by
  obtain ⟨l,r,root,rd,lo,hi,q⟩ := v.read
  exact ⟨l,r,root,p.refer rd rfl lo rfl,p.opaque.first lo rfl,p.opaque.first hi rfl,p.query q⟩

theorem Plain.nav (p : Plain h S) {t w}
    (v : PageSeekMachine.Stored addr slot fb tag h t i j w) :
    PageSeekMachine.Stored addr slot fb tag (mask h S) t i j w := by
  induction v with
  | tip rd raw valid ref => exact .tip (p.terminal rd rfl rfl) (p.opaque.cut raw) valid (p.ref ref)
  | fork cut valid rd ref _ _ l r =>
    obtain ⟨a,b,aux,key,rest⟩ := cut
    exact .fork (p.opaque.cut ⟨a,b,aux,key,rest⟩) valid (p.refer rd rfl key rfl)
      (p.ref ref) l r

theorem Plain.side (p : Plain h S) {st}
    (v : NavigationSidecar.At addr slot fb tag h st i j k) :
    NavigationSidecar.At addr slot fb tag (mask h S) st i j k := by
  obtain ⟨a,d,key,read,nav,l,r,site,vl,vr⟩ := v.get
  exact ⟨a,d,key,p.opaque.second read rfl,p.nav nav,p.opaque.cut l,p.opaque.cut r,p.opaque.hold l site,vl,vr⟩

end DCH.Primal.Physical.ChartIndex.Buckets.PairPage

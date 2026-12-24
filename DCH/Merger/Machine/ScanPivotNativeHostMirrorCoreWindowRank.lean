module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowVertical
import Mathlib.Tactic

/-! The PM guard addresses delimit exactly the first and past positions of the array in the phase certificate. Reading one neighbor on either side suffices for both endpoint verticals. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

open Reestablish

theorem Thread.cut {h L loc x U V} (th : Thread h L loc) (arr : ColumnArray L) (shape : L=U++V)
    (hit : arr.Valid x) (span : InnerSpan L x)
    (low : ∀p∈U,p.1≤x) (high : ∀p∈V,x<p.1) :
    ∃a b,U.getLast?=some a ∧ V.head?=some b ∧
      read h (loc a) 6=some (.ptr (loc b)) ∧ read h (loc b) 1=some (.ptr (loc a)) ∧
      arr.index x=U.length ∧ Nonempty (Beside h (loc a) (loc b) x (arr.vertical x)) := by
  obtain ⟨⟨p,m,l⟩,q,n,r⟩ := span
  rw [shape] at m n
  have inU := (List.mem_append.mp m).resolve_right fun z => l.asymm (high _ z)
  have inV := (List.mem_append.mp n).resolve_left fun z => r.not_ge (low _ z)
  obtain ⟨a,ha⟩ : ∃a,U.getLast?=some a := by
    cases eq : U.getLast? with
    | none => rw [List.getLast?_eq_none_iff.mp eq] at inU;contradiction
    | some a => exact ⟨a,rfl⟩
  obtain ⟨b,hb⟩ : ∃b,V.head?=some b := by
    cases eq : V.head? with
    | none => rw [List.head?_eq_none_iff.mp eq] at inV;contradiction
    | some b => exact ⟨b,rfl⟩
  obtain ⟨P,ps⟩ := List.getLast?_eq_some_iff.mp ha
  obtain ⟨Q,qs⟩ := List.head?_eq_some_iff.mp hb
  have eq : L=P++a::b::Q := by rw [shape,ps,qs,List.append_assoc];rfl
  obtain ⟨f,g,idx,t⟩ := th.beside arr eq hit ⟨low a (List.mem_of_getLast? ha),high b (List.mem_of_mem_head? hb)⟩
  exact ⟨a,b,ha,hb,f,g,by simp [idx,ps],t⟩

structure Edges (s : Mem) {L} (arr : ColumnArray L) (lo hi : ℝ) where
  i : ℕ
  j : ℕ
  u : ℕ
  v : ℕ
  left : s.reg 173=.ptr i
  right : s.reg 174=.ptr v
  next : read s.heap i 6=some (.ptr j)
  prev : read s.heap v 1=some (.ptr u)
  first : Beside s.heap i j lo (arr.vertical lo)
  last : Beside s.heap u v hi (arr.vertical hi)
  lower : arr.index lo=arr.keys.first
  upper : arr.index hi=arr.keys.past

theorem Found.edges {s L loc x lo hi} {c : Reestablish.Cursor L x}
    (found : Found s L (c.collect lo hi) loc) (arr : ColumnArray L)
    (sorted : L.Pairwise fun p q => p.1<q.1) (mid : x∈Set.Icc lo hi)
    (left : InnerSpan L lo) (right : InnerSpan L hi)
    (valid : ∀y∈Set.Icc lo hi,arr.Valid y) (sz : arr.keys.size=(c.collect lo hi).middle.length) :
    Nonempty (Edges s arr lo hi) := by
  obtain ⟨P,Q,repr,prev,next,l,r,m,_⟩ := c.collect_spec mid sorted
  have le := mid.1.trans mid.2
  have shape := repr.trans (List.append_assoc ..)
  obtain ⟨a,b,ap,_,f,_,idx,⟨lower⟩⟩ := found.thread.cut arr shape (valid lo ⟨le_rfl,le⟩) left l
    (fun p hit => (List.mem_append.mp hit).elim (fun z => (m p z).1) (fun z => le.trans_lt (r p z)))
  obtain ⟨u,v,_,vq,_,g,jdx,⟨upper⟩⟩ := found.thread.cut arr repr (valid hi ⟨le,le_rfl⟩) right
    (fun p hit => (List.mem_append.mp hit).elim (fun z => (l p z).trans le) (fun z => (m p z).2)) r
  have start := found.previous
  have stop := found.following
  rw [prev,ap] at start
  rw [next,vq] at stop
  have lbd := (arr.index_bounds lo).1
  have rbd := (arr.index_bounds hi).2
  rw [List.length_append] at jdx
  rw [SplitArraySpec.size] at sz
  exact ⟨⟨loc a,loc b,loc u,loc v,start,stop,f,g,lower,upper,by omega,by omega⟩⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands

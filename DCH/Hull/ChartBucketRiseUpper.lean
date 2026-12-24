module

public import DCH.Hull.ChartBucketRiseEffects
import Mathlib.Tactic

/-! A height-two root and its two children can be traversed by the
ordinary numeric query and by the historical update machine. Both views
exclude the secondary storage touched by a later split evacuation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

variable {xx yy : Parent} {g : Branch→ℕ}
variable {lh rh ll rr : ℕ}


def slots (f : Named→ℕ) (g : Branch→ℕ) (lo : ℕ) : Handles
  | 0,y => f y
  | 1,y => g y
  | _+2,_ => lo

def upperStore (c : Config) (xx yy : Parent) :=
  PairPage.pair (entry (branch c xx)) (entry (branch c yy))

def topTree (c : Config) (i : ℕ) (xx yy : Parent) : Sentinels.Symbolic.RecordKeys.Tree 2 :=
  (i,upperStore c xx yy)

theorem topName (c : Config) (i : ℕ) (xx yy : Parent) :
    Root.named c.tag (.live 2 (Sentinels.Symbolic.pair i xx yy))=.live 2 (topTree c i xx yy) := by
  rw [Root.named,←pair_named]
  rfl

structure Upper (c : Config) (m : Fleet) (h : Rows 6) (fb : Row)
    (i : ℕ) (xx yy : Parent) (f : Named→ℕ) (g : Branch→ℕ) (side lo hi : ℕ) : Prop where
  link : ∃row p,h.lookup (c.page i)=some row ∧ row 0=.ptr p ∧
    row 4=.ptr (c.registry.nodes.address (.head i)) ∧
    Shield.Ordinary (Locate.addr c 1) (Arena.project h) (upperStore c xx yy) p
  nav : NavigationSidecar.At (Locate.addr c 1) g fb c.tag (Arena.project h)
    (upperStore c xx yy) side lo hi
  base : Held (Arena.project h) (m (c.page i)).header 3 (.ptr side)
  left : ∃s j,ResidentRoot c m h fb xx f s (g (branch c xx)) j
  right : ∃s j,ResidentRoot c m h fb yy f s (g (branch c yy)) j
  different : xx.1≠yy.1
  active : c.active i ∧ c.active xx.1 ∧ c.active yy.1

theorem rep (data : ResidentRoot c m h fb z f side left_ right_)
    (safe : Closed c m h) (active : c.active z.1) :
    VerticalPathMachine.Rep c.page (Arena.project (mask h (hidden c m))) 1 (branch c z) := by
  obtain ⟨v,rt,rd,ptr,_,dir⟩ := data.link
  let q := mask h (hidden c m)
  refine ⟨_,rt,LeafPage.data (kept_page (safe.allocated _ active) rd),ptr,?_,?_⟩
  · rw [mask_project];exact safe.guarded.query dir
  · intro w
    let e := (selected (↑w) (store c z).dir).ret
    change VerticalPathMachine.Rep c.page (Arena.project q) 0 e.data
    obtain ⟨i,hi,hie⟩ := List.mem_map.mp (path (↑w) (store c z).dir)
    obtain ⟨y,hy,seat⟩ := data.children i hi
    obtain ⟨row,look,leaf,_⟩ := seat.page
    rw [←hie,hy]
    exact ⟨_,LeafPage.data (kept_page (safe.allocated _ seat.live) look),leaf⟩

theorem subdirectory (data : ResidentRoot c m h fb z f side (g (branch c z)) right_)
    (safe : Closed c m h) (lo : ℕ) :
    HierarchySeekMachine.Stored (Locate.addr c) (slots f g lo) fb c.tag (Arena.project (mask h (hidden c m)))
      1 (branch c z) (.ptr side) := by
  let addr := Locate.addr c
  let sl := slots f g lo
  have p := safe.guarded
  have at_ : NavigationSidecar.At (addr 0) (sl 0) fb c.tag (Arena.project (mask h (hidden c m)))
      (store c z) side (g (branch c z)) right_ := by
    rw [mask_project];exact p.sidecar data.nav
  refine NavigationSidecar.At.hierarchy (addr:=addr) (slots:=sl) (t:=tree c 1 z)
    at_ rfl (next:=fun _ => .nil) ?_
  intro e he
  obtain ⟨y,hy,seat⟩ := data.children _ he
  subst e
  have bound := seat.tip (addr 0) (sl 0) rfl rfl
  obtain ⟨_,_,_,_,_,_,_,key,_,valid,_⟩ := bound.get
  change PageKeyMachine.CutAt (Arena.project h) fb (sl 0 (PairPage.name c y)) (.key (PairPage.name c y).2) at key
  rw [mask_project]
  exact .leaf (p.shield.hold key seat.use.closed) (p.shield.cut key) valid

namespace Upper
variable (data : Upper c m h fb i xx yy f g side left_ right_)
include data

theorem nodes {j : ℕ}
    (mem : j∈(Sentinels.Symbolic.Root.live 2 (Sentinels.Symbolic.pair i xx yy)).nodes) :
    c.active j ∧ ∃row,h.lookup (c.page j)=some row ∧ row 4=.ptr (c.registry.nodes.address (.head j)) := by
  obtain ⟨_,_,left⟩ := data.left
  obtain ⟨_,_,right⟩ := data.right
  change j∈i::((Sentinels.Symbolic.Root.live 1 xx).nodes++
    ((Sentinels.Symbolic.Root.live 1 yy).nodes++[])) at mem
  rw [List.append_nil,List.mem_cons,List.mem_append] at mem
  rcases mem with rfl|mem|mem
  · obtain ⟨_,_,rd,_,back,_⟩ := data.link
    exact ⟨data.active.1,_,rd,back⟩
  · rcases left.nodes mem with rfl|⟨_,_,rfl,seat⟩
    · obtain ⟨_,_,rd,_,back,_⟩ := left.link
      exact ⟨data.active.2.1,_,rd,back⟩
    · obtain ⟨_,rd,_,back⟩ := seat.page
      exact ⟨seat.live,_,rd,back⟩
  · rcases right.nodes mem with rfl|⟨_,_,rfl,seat⟩
    · obtain ⟨_,_,rd,_,back,_⟩ := right.link
      exact ⟨data.active.2.2,_,rd,back⟩
    · obtain ⟨_,rd,_,back⟩ := seat.page
      exact ⟨seat.live,_,rd,back⟩


theorem routing (safe : Closed c m h)
    (ptr : c.root=.ptr (c.page i))
    (eq : epoch.tree.root=.live 2 (Sentinels.Symbolic.pair i xx yy)) :
    Routing c h m epoch := by
  obtain ⟨v,rt,rd,edge,_,dir⟩ := data.link
  let q := mask h (hidden c m)
  refine ⟨⟨Arena.project q,?_,NavigationSpliceRepack.projected (mask_keep h (hidden c m)),?_⟩,?_⟩
  · rw [eq,topName]
    refine ⟨ptr,_,rt,LeafPage.data (kept_page (safe.allocated _ data.active.1) rd),edge,?_,?_⟩
    · unfold q;rw [mask_project];exact safe.guarded.query dir
    · intro w
      let e := (selected (↑w) (upperStore c xx yy).dir).ret
      change VerticalPathMachine.Rep c.page (Arena.project q) 1 e.data
      have mem : e.data∈[branch c xx,branch c yy] := path (↑w) (upperStore c xx yy).dir
      rcases List.mem_cons.mp mem with hit|hit
      · rw [hit]
        obtain ⟨_,_,left⟩ := data.left
        exact rep left safe data.active.2.1
      · rw [List.mem_singleton.mp hit]
        obtain ⟨_,_,right⟩ := data.right
        exact rep right safe data.active.2.2
  · rw [Arena.project_keys,show q.keys=h.keys\hidden c m from mask_keys ..]
    intro i hi
    have := (Finset.mem_sdiff.mp hi).2
    simp only [PairPage.hidden,Finset.mem_sdiff] at this
    tauto
  · rw [eq]
    exact fun _ hi => (data.nodes hi).1

theorem stable (safe : Closed c m h)
    (eq : epoch.tree.root=.live 2 (Sentinels.Symbolic.pair i xx yy)) :
    Stream.Stable c h m epoch fb (.ptr side) := by
  let q := mask h (hidden c m)
  let sl := slots f g left_
  obtain ⟨ls,_,left⟩ := data.left
  obtain ⟨rs,_,right⟩ := data.right
  refine ⟨q,⟨?_,?_⟩,mask_keep h (hidden c m),?_⟩
  · rw [eq,topName]
    have view : NavigationSidecar.At (Locate.addr c 1) (sl 1) fb c.tag (Arena.project q)
        (upperStore c xx yy) side left_ right_ := by
      unfold q;rw [mask_project];exact safe.guarded.sidecar data.nav
    refine ⟨sl,NavigationSidecar.At.hierarchy (addr:=Locate.addr c) (slots:=sl)
      (t:=topTree c i xx yy) view rfl
      (next:=fun e => .ptr (if e.data.1=xx.1 then ls else rs)) ?_⟩
    intro e he
    change e∈[entry (branch c xx),entry (branch c yy)] at he
    rcases List.mem_cons.mp he with rfl|hit
    · rw [ite_eq_left (show (entry (branch c xx)).data.1=xx.1 from rfl)]
      exact subdirectory left safe left_
    · obtain rfl := List.mem_singleton.mp hit
      rw [ite_eq_right (show (entry (branch c yy)).data.1≠xx.1 from data.different.symm)]
      exact subdirectory right safe left_
  · rw [eq]
    intro j hj
    obtain ⟨active,_,rd,back⟩ := data.nodes hj
    exact ⟨_,kept_page (safe.allocated _ active) rd,back⟩
  · unfold q;rw [mask_keys]
    intro i hi
    have := (Finset.mem_sdiff.mp hi).2
    simp only [PairPage.hidden,Finset.mem_sdiff] at this
    tauto

theorem site (safe : Closed c m h) :
    Enrol.Extent c.tag h (mask h (c.area m)) fb (m (c.page i)).header
      (Sentinels.Symbolic.self 2 (Sentinels.Symbolic.pair i xx yy)) := by
  obtain ⟨base,rd,ptr⟩ := data.base
  obtain ⟨v,read,rfl⟩ := LeafPage.Numeric.physical rd
  obtain ⟨idx,p,key,lk,_,lower,upper,_,lv,uv⟩ := data.nav.get
  have op := safe.shield
  have side_ : (Arena.project (F:=4) (mask h (c.area m))).lookup side=some
      (BTree.Addressed.DirectoryMachine.row (.ptr idx) (.scalar ((upperStore c xx yy).arity:ℝ)) (.ptr left_) (.ptr right_)) := by
    rw [mask_project];exact op.second lk rfl
  obtain ⟨w,look,eq⟩ := LeafPage.Numeric.physical side_
  unfold Enrol.Extent
  rw [←self_named,←pair_named]
  refine ⟨v,side,w,left_,right_,read,ptr,look,congrFun eq 2,congrFun eq 3,⟨?_,lv⟩,⟨?_,uv⟩⟩
  · rw [mask_project];exact op.cut lower
  · rw [mask_project];exact op.cut upper


end Upper
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat

module
public import DCH.Unified.Merger.SpineFront.MarkBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList Extract SymbolicApply
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f (low s) owned ext x a lo hi rows l r)

variable {k : Heap} {t : Machine}

include post
theorem PostSlab.extendPatch (sp : Split t.heap k s.heap) (eq : t.reg = s.reg) :
    PostSlab root I J K G u b flip p xs h (k ∪ f) (low t) owned ext x a lo hi rows l r ∧
      k.Disjoint f := by
  have part := post.split
  change Split s.heap owned (ext ∪ f) at part
  rw [part.eq] at sp
  obtain ⟨frame,dis⟩ := sp.swap part.sep
  have trans : Split (k ∪ (ext ∪ f)) k (ext ∪ f) := ⟨rfl,dis⟩
  obtain ⟨swap,kf⟩ := trans.swap post.disjoint
  rw [swap.eq] at frame
  have reg : (low t).reg = (low s).reg := by simp [low,Store.base,eq]
  obtain ⟨_,_,div⟩ := post.detached
  have read (i) (m : i ∈ (rows.map Prod.snd).flatMap SiteData.ids) :
      t.heap.lookup i = owned.lookup i := by
    rw [frame.eq,Finmap.lookup_union_left (show i ∈ owned by
      rw [←Finmap.mem_keys,div.keys];exact List.mem_toFinset.mpr m)]
  exact ⟨{post with
    saved := post.saved.keep (fun i _ => congrFun reg i)
    head := (congrFun reg 1).trans post.head
    split := frame
    disjoint := swap.sep
    queue := Cursor.moveRows div.queue (fun i m => read _ ((Cursor.subkeys _).subset m))
    live := fun z m => RetireQueue.move_closed (div.closed z m) fun i n =>
      read _ (List.mem_flatMap.mpr ⟨_,m,n⟩)},kf⟩

omit post in
theorem patchSplit (sp : Split t.heap owned (ext ∪ (k ∪ f)))
    (sep : ext.Disjoint (k ∪ f)) (kf : k.Disjoint f) :
    Split t.heap owned ((k ∪ ext) ∪ f) ∧ (k ∪ ext).Disjoint f ∧
    Split t.heap k (owned ∪ (ext ∪ f)) := by
  obtain ⟨ke,ef⟩ := (show Split (ext ∪ (k ∪ f)) ext (k ∪ f) from ⟨rfl,sep⟩).swap kf
  have main := sp
  rw [ke.eq] at main
  have split := (main.swap ke.sep).1
  rw [←Finmap.union_assoc (s₁:=k)] at main
  exact ⟨main,rows_disjoint_union_left.mpr ⟨kf,ef⟩,split⟩

omit post in
theorem early_link {D : Directory} {v y : Store R_win 10}
    (mark : BuiltOwners D x a lo hi xs v y) :
    ∃ k, ∃ vs : List Loc, ∃ e, let fresh := vs.map (assigned x lo a.pivot hi)
      Split y.heap k v.heap ∧ k.keys.card = 4 * xs.length ∧
      PacketBases D fresh ∧ fresh.map Loc.point = packet false a.pivot.side xs ∧
      PacketFields k a.pivot.side fresh ∧ TaggedLane.Tagged k fresh (fun _ _ => none) ∧ TaggedLane.Assets k fresh ∧ PacketChart k fresh ∧
      (∀ q ∈ fresh, ∀ w ∈ fresh, q.node ≠ w.addr) ∧
      Ends (mainBank y) k (fresh.map Loc.addr) (fresh.map Loc.node) e ∧
      (mainBank y).reg 8 = .nil ∧
      y.reg (markBank centerAliveReg) = .scalar (if flag x a lo hi (CutList.payload fresh) then 1 else 0) := by
  obtain ⟨_,res⟩ := mark.packet
  obtain ⟨k,vs,e,sp,len,_,bases,pts,pointers,tag,assets,chart,apart,ends,nil,bit⟩ := res.result
  exact ⟨k,vs,e,sp,len,bases,pts,pointers,tag,assets,chart,apart,ends,nil,bit⟩

end DCH.Unified.Merger.SpineFront

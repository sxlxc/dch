module
public import DCH.Unified.Merger.DisjointCoreBack.LocalHit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open GuardWindow GuardWindowBridge Schedule Queue
open DCH.Merger.Physical
namespace LocalSearch

def Stream (f phy : Heap) (pool : Finset Point) (es : Entries) : List Event → Prop
  | [] => True
  | e::xs => f.lookup e.slot = some e.row ∧ e.row 3 = headE xs ∧
    (∃ base, Valid base pool es e) ∧ Nonempty (Clipped phy e) ∧ e.slot ∉ phy ∧ Stream f phy pool es xs

structure Result (xs : List Event) (f g : Heap) (qs : List Ticket) (rs : List SearchResult) : Prop where
  order : qs.map unpack = xs
  hits : List.Forall₂ Sound qs rs
  written : List.Forall₂ (fun q r => Sound q r ∧ g.lookup q.slot = some (contact q r)) qs rs
  keys : g.keys = f.keys
  outside : ∀ i ∉ xs.map Event.slot, g.lookup i = f.lookup i

variable {s : Mem} {es : Entries} {xs : List Event} {f saved phy : Heap} {pool : Finset Point}

theorem Stream.move {g : Heap} (a : Stream f phy pool es xs)
    (eq : ∀ i ∈ xs.map Event.slot, g.lookup i = f.lookup i) : Stream g phy pool es xs := by
  induction xs with
  | nil => trivial
  | cons e xs ih =>
    obtain ⟨l,n,v,c,m,r⟩ := a
    exact ⟨(eq _ List.mem_cons_self).trans l,n,v,c,m,ih r (fun _ k => eq _ (.tail _ k))⟩

def drain := repeatWhileNeq (Fin.castAdd Queue.R 0) (Fin.castAdd Queue.R 8)
  (Fin.castAdd Queue.R 8) event

theorem loop_runs (a : Stream f phy pool es xs) (sp : Split s.heap saved f)
    (ls : Saved.Listing saved (s.reg 9) es) (cap : es.length ≤ 12)
    (inc : CertRefine.Seed.Contains phy f) (nd : (xs.map Event.slot).Nodup)
    (cur : s.reg 0 = headE xs) (nil : s.reg 8 = .nil)
    (b : Fin Queue.R → Word) (nul : b Queue.null = .nil) :
    ∃ (t : Mem) (b' : Fin Queue.R → Word), ∃ g qs rs,
      drain.Runs (Banks.store s.reg b s.heap) (Banks.store t.reg b' t.heap)
        (239*xs.length+Queue.cost rs) (s.size+xs.length) ∧
      Split t.heap saved g ∧ Result xs f g qs rs ∧ t.reg 8 = .nil ∧ t.reg 9 = s.reg 9 := by
  induction xs generalizing s f b with
  | nil =>
    have eq : (Banks.store s.reg b s.heap).reg (Fin.castAdd Queue.R 0) =
        (Banks.store s.reg b s.heap).reg (Fin.castAdd Queue.R 8) := by
      rw [Banks.left_reg,Banks.left_reg];exact cur.trans nil.symm
    exact ⟨s,b,f,[],[],whileNeq_done eq,sp,⟨rfl,.nil,.nil,rfl,fun _ _ => rfl⟩,nil,rfl⟩
  | cons e xs ih =>
    obtain ⟨rd,n,⟨_,v⟩,⟨cl⟩,off,tail⟩ := a
    have mem := Finmap.mem_of_lookup_eq_some rd
    have sub : CertRefine.Seed.Contains f s.heap := by
      rw [sp.eq];exact fun _ _ => TieBookWrapper.rightRead sp.sep
    have tape := ls.change (g:=s.heap) (fun _ m => by
      rw [sp.eq];exact Finmap.lookup_union_left
        (Finmap.mem_keys.mp (ls.path.mem_keys _ (List.mem_map_of_mem m))))
    obtain ⟨y,c,q,r,go,heap,eq,sound,next_,zero,keep,nul'⟩ := hit v cl
      (fun _ _ l => sub _ _ (inc _ _ l)) off (sub _ _ rd) cur tape cap nil b nul
    subst e
    change q.slot ∉ phy at off
    change q.slot ∈ f at mem
    change y.heap = s.heap.insert q.slot (contact q r) at heap
    let g := f.insert q.slot (contact q r)
    have free : q.slot ∉ saved := fun m => sp.sep _ m mem
    have part : Split y.heap saved g := by
      rw [heap,sp.eq]
      have sep := rows_disjoint_insert_left (rows_disjoint_comm sp.sep) free (row:=contact q r)
      exact ⟨by rw [rows_union_comm sp.sep,Finmap.insert_union,rows_union_comm sep],
        rows_disjoint_comm sep⟩
    obtain ⟨ne,rest⟩ := List.nodup_cons.mp nd
    change q.slot ∉ xs.map Event.slot at ne
    have sub' : CertRefine.Seed.Contains phy g := by
      intro i v lk
      exact (Finmap.lookup_insert_of_ne _ (show i ≠ q.slot from
        fun k => off (k ▸ Finmap.mem_of_lookup_eq_some lk))).trans (inc _ _ lk)
    have path := tail.move (g:=g) (fun _ m =>
      Finmap.lookup_insert_of_ne _ (fun k => ne (k ▸ m)))
    obtain ⟨t,d,j,qs,rs,run,pair,out,k,l⟩ := ih path part (keep.symm ▸ ls) sub' rest
      (next_.trans n) zero c nul'
    have same : g.keys = f.keys := by
      unfold g;rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr mem)]
    have size : y.size = s.size := by
      unfold Store.size;rw [part.size,same,sp.size]
    have ay : (Banks.store y.reg c y.heap).size = s.size := size
    have ax : (Banks.store s.reg b s.heap).size = s.size := rfl
    have diff : (Banks.store s.reg b s.heap).reg (Fin.castAdd Queue.R 0) ≠
        (Banks.store s.reg b s.heap).reg (Fin.castAdd Queue.R 8) := by
      rw [Banks.left_reg,Banks.left_reg,cur,nil];simp [headE,Arena.front]
    refine ⟨t,d,j,q::qs,r::rs,(whileNeq_step diff go run).mono
      (by simp [Queue.cost];omega) (by rw [List.length_cons];omega),pair,
      ⟨by simp [out.order],.cons sound out.hits,
      .cons ⟨sound,(out.outside _ ne).trans (Finmap.lookup_insert _)⟩ out.written,
      out.keys.trans same,?_⟩,k,l.trans keep⟩
    intro i m
    obtain ⟨neq,absent⟩ := not_or.mp (mt List.mem_cons.mpr m)
    exact (out.outside _ absent).trans (Finmap.lookup_insert_of_ne _ neq)

end LocalSearch

end DCH.Unified.Merger.DisjointCoreBack

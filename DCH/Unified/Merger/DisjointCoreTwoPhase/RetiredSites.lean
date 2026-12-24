module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Retirement
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open DCH.Unified.JoinDelete
namespace Cleanup

def lineHeap : Option Line → Heap
  | none => ∅
  | some l => single l.addr (lineRow l)

def descriptor (d : BoundRec) (stop : Word) :=
  lineHeap d.line ∪ single d.addr (boundRow d stop)

def isolated (d : BoundRec) (stop : Word) :=
  (lineHeap d.line).Disjoint (single d.addr (boundRow d stop))

theorem descriptor_owns {d : BoundRec} {stop : Word} (sep : isolated d stop) :
    endpoint.owns (.ptr d.addr) (descriptor d stop) := by
  refine Chain.cons (r:=boundRow d stop) (b:=∅) ?_ Chain.nil Finmap.notMem_empty sep
  refine ⟨_,∅,Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _),?_,rfl⟩
  change line.owns (optPtr (d.line.map Line.addr)) (lineHeap d.line)
  cases d.line with
  | none => exact Chain.nil
  | some l =>
    change line.owns (.ptr l.addr) (single l.addr (lineRow l))
    rw [← Finmap.empty_union (s₁:=single l.addr _)]
    exact Chain.cons (r:=lineRow l) (b:=∅) rfl Chain.nil Finmap.notMem_empty (TieBookWrapper.emptySep _)

theorem descriptor_size {d : BoundRec} {stop : Word} (sep : isolated d stop) :
    1 ≤ (descriptor d stop).keys.card ∧ (descriptor d stop).keys.card ≤ 2 := by
  rw [descriptor,rows_union_card sep]
  cases d.line <;> simp [lineHeap,single,keys_insert_eq]

/-- Only the descriptors, their lines and the site header are retired.
The splitter has been transferred. Field 9 is the retirement link. -/
inductive RetiredSites : Heap → Word → List SiteData → Prop
  | nil : RetiredSites ∅ .nil []
  | cons {g : Heap} {w : Word} {zs : List SiteData} {z : SiteData} {a b l r p q : Word}
      (tail : RetiredSites g w zs) (owner : z.owner = none)
      (lo : isolated z.lo a) (hi : isolated z.hi b)
      (diff : (descriptor z.lo a).Disjoint (descriptor z.hi b))
      (fresh : z.addr ∉ g) (dis : (descriptor z.lo a ∪ descriptor z.hi b).Disjoint
        (g.insert z.addr (siteRow z p q l r w))) :
      RetiredSites (descriptor z.lo a ∪ descriptor z.hi b ∪
        g.insert z.addr (siteRow z p q l r w)) (.ptr z.addr) (z::zs)

variable {h f g frame : Heap} {w : Word} {zs : List SiteData}

theorem RetiredSites.owns (rows : RetiredSites h w zs) : retired.owns w h := by
  induction rows with
  | nil => exact Chain.nil
  | @cons g w zs z a b l r p q _ _ lo hi diff fresh dis ih =>
    refine Chain.cons (r:=siteRow z p q l r w) ?_ ih fresh dis
    exact ⟨_,_,rfl,diff,descriptor_owns lo,_,∅,Finmap.union_empty.symm,
      rows_disjoint_comm (TieBookWrapper.emptySep _),descriptor_owns hi,rfl⟩

theorem RetiredSites.size (rows : RetiredSites h w zs) :
    3*zs.length ≤ h.keys.card ∧ h.keys.card ≤ 5*zs.length := by
  induction rows with
  | nil => simp
  | cons _ _ lo hi diff fresh dis ih =>
    rw [rows_union_card dis,rows_union_card diff,
      keys_insert_card_of_notMem _ (fun m => fresh (Finmap.mem_keys.mp m)),List.length_cons]
    have := descriptor_size lo
    have := descriptor_size hi
    omega

theorem release_sites {s : State} (part : Split s.heap h frame)
    (sites : RetiredSites h (s.reg (port 0)) zs) :
    ∃ t, routine.Runs s t (310*zs.length+62) s.size ∧ t.heap = frame ∧
      t.size + h.keys.card = s.size := by
  obtain ⟨t,go,hp,sz,_⟩ := routine_runs part sites.owns
  exact ⟨t,go.mono (by rw [show retired.rate = 62 from rfl];have := sites.size;omega)
    le_rfl,hp,sz⟩

end Cleanup

end DCH.Unified.Merger.DisjointCoreTwoPhase

module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RepackStart
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MaskData
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecSurface
import Mathlib.Tactic

/-! Extend local marker repair across the caller frame and the returned report. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

variable {D : ℕ → Prop} {q p w : Word}


namespace Repack
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Returned)
open SpineBack (Output)
variable {P : Invariant} {E : Directory} {k k' : ℕ} {J : Inputs} {G : Finset Point}
  {flip side : Bool} {z : Point} {L : List Point} {m out : Start.Memory} {u' : Name}

theorem frame (ret : Output flip E I J G z u g h f w) :
    ∃ b, Split g h b ∧ ∀ a j, Split a j b → Output flip E I J G z u a j f w := by
  cases flip
  · obtain ⟨tape,eq,sep,off,report⟩ := (show Returned _ _ _ _ _ _ from ret).parts
    obtain ⟨sp,af⟩ := Split.swap ⟨eq,sep⟩ off
    refine ⟨_,sp,fun heap j part => ?_⟩
    obtain ⟨final,hf⟩ := part.swap af
    exact ⟨tape,final.eq,final.sep,hf,report⟩
  obtain ⟨eq,sep,ptr⟩ := (show g = h ∪ f ∧ h.Disjoint f ∧ w = .ptr (u z) from ret)
  exact ⟨f,⟨eq,sep⟩,fun _ _ part => ⟨part.eq,part.sep,ptr⟩⟩

theorem split (a : Rows x root h) (in_ : Split s.heap g f)
    (mask : Packed D h g) (safe : sound x D) :
    h.Disjoint f ∧ Packed D (h ∪ f) s.heap ∧
      ∀ t : Mem, Compressed x (h ∪ f) t.heap → ∃ y, Compressed x h y ∧ Split t.heap y f := by
  have off : h.Disjoint f := fun i mi => in_.sep i (mask.mem.mpr mi)
  refine ⟨off,?_,?_⟩
  · rw [in_.eq]
    apply mask.merge
    refine ⟨fun i => ?_⟩
    cases rd : f.lookup i with
    | none => rfl
    | some row =>
      have no : ¬D i := fun m =>
        off i (local_mark a (safe _ m)) (Finmap.mem_of_lookup_eq_some rd)
      rw [Option.map_some,compress_keep no]
  intro t done
  obtain ⟨y,next⟩ := Packed.exists_heap (Deep x) h
  exact ⟨y,next,done.unique (frame_mask a next off),fun i mi => off i (next.mem.mp mi)⟩

theorem interval (eq : xs.map Loc.addr = ((l::vs)++[r]).map Loc.addr) :
    ∃ a ys b, xs = (a::ys)++[b] ∧ a.addr = l.addr ∧ b.addr = r.addr ∧
      ys.length = vs.length := by
  rw [List.map_append,List.map_cons] at eq
  obtain ⟨front,last,cut,head,rem⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨a,ys,rfl,left,more⟩ := List.map_eq_cons_iff.mp head
  obtain ⟨b,tail,rfl,right,none⟩ := List.map_eq_cons_iff.mp rem
  have small : tail = [] := by simpa using none
  exact ⟨a,ys,b,by rwa [small] at cut,left,right,by simpa using congrArg List.length more⟩

variable {job : Start.Work root I J K G u side flip z L h f m out}

theorem after (entry : Shallow P E root I K u k h job.x z)
    (pend : Pending P E root J G u' k' g x D) (data : MaskData job x D)
    (tags : P.holds x J G → TaggedCuts x)
    (ret : Output flip E I J G z u' s.heap g f (s.reg 0))
    (left : s.reg 2 = .ptr job.lo.addr) (right : s.reg 10 = .ptr job.hi.addr) :
    ∃ t y, localCode.Runs s t (26*job.vs.length+70) s.size ∧ Into s t ∧
      Stored P E root J G u' k' y ∧ Output flip E I J G z u' t.heap y f (t.reg 0) ∧
      ∃ base, FundedAt P E root J G u' k' base x ∧ Compressed x base y := by
  obtain ⟨_,_,past⟩ := job.post.slab
  obtain ⟨_,funded,prior⟩ := entry.prior
  have old := prior past.near past.pivot
  have complete := data.complete fun i deep lo hi => by
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (local_mark (bare funded.layout) deep)
    exact ⟨_,old.read lk,compress_mark (show peeled job.x job.lo job.hi i from ⟨deep,lo,hi⟩)⟩
  obtain ⟨pre,mid,tail,eq,addr⟩ := data.span
  obtain ⟨l,vs,r,rfl,lo,hi,len⟩ := interval addr
  obtain ⟨base,ready,mask,safe⟩ := pend.layout
  obtain ⟨b,sp,deliver⟩ := frame ret
  obtain ⟨off,packed,bring⟩ := split (s:=s) (bare ready.layout) sp mask safe
  obtain ⟨t,run,done_,keep⟩ := local_runs ready.layout (s:=s) ⟨rfl,off⟩ eq packed safe
    (by rw [addr]; exact complete) (by rwa [lo]) (by rwa [hi])
  obtain ⟨y,mark,final⟩ := bring t done_
  rw [len] at run
  exact ⟨t,y,run,keep,⟨_,base,ready,ready.layout,tags ready.extra,mark⟩,
    by rw [keep.1]; exact deliver _ _ final,base,ready,mark⟩

end Repack

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

module
public import DCH.Unified.Merger.DisjointCoreFront.Isolated
public import DCH.Unified.Merger.DisjointCoreFront.Stage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {b low : Bool} {r k : ℕ} {h f : Heap} {s : Store R_front 10}
  {I J : Inputs} {K G : Finset Point} {u : Point → ℕ} {p : Point}
  {d : Directory} {xs : List Point}

def disconnectRoutine : Routine R_front 10 := unhook.bank spare

/-- No window or owner addresses are supplied by the caller. The two
optional owner headers are retained in ports 27 and 28 for extraction. -/
theorem disconnectRoutine_runs (rep : DraftRep d r I K u k h)
    (full : ∀ x, Graph x r h → Logical x I K u → x.Anchored)
    (edit : PerturbedEdit I K b p xs J G low) (part : Split s.heap h f)
    (cur : (wide s).reg 0 = .ptr (u p)) :
    ∃ t w y a x j, disconnectRoutine.Runs s t 1829 s.size ∧
      (wide t).reg 0 = (wide s).reg 0 ∧ (wide t).reg 1 = (wide s).reg 1 ∧
      (wide t).reg 9 = (wide s).reg 9 ∧ Split t.heap w f ∧ w.keys = h.keys ∧
      DraftRep d r I K u k w ∧ Graph y r w ∧ Logical y I K u ∧
      Located y b a ∧ Readable w a ∧ a.pivot.addr = u p ∧
      a.pivot.point = real K b p ∧ a.pivot.base = some (d.base p) ∧ Isolated y w a.pivot ∧
      Graph x r h ∧ Logical x I K u ∧ y = {x with jump := y.jump} ∧
      (x.lane b)[j]? = some a.pivot ∧
      Guard.Recorded x b j a.pivot false ((wide t).reg 27) ∧
      Guard.Recorded x b j a.pivot true ((wide t).reg 28) := by
  obtain ⟨x,g,l,base,cost⟩ := rep.layout
  obtain ⟨a,pos,rd,eq,pt,_⟩ := locate_pivot g l base edit.pivot.1 edit.pivot.2.1
  obtain ⟨lo,hi,n⟩ := locate_neighbors l pos edit pt
  obtain ⟨j,hj,idx,_⟩ := pos.source
  have loc := List.getElem?_eq_some_iff.mpr ⟨hj,idx⟩
  obtain ⟨t,w,y,go,zero,one,nine,sp,keys,graph,logic,same,no,left,right⟩ :=
    unhook_runs (s:=wide s) g l (full x g l) part rd (by rw [eq];exact cur) n loc
  obtain ⟨dir,_,out⟩ := same_core base cost graph logic keys same
  obtain ⟨a',src,read,addr,point,bse,_⟩ :=
    locate_pivot graph logic dir edit.pivot.1 edit.pivot.2.1
  obtain ⟨i,hi',e,_⟩ := src.source
  have lane := congrArg Data.lane same
  change y.lane = x.lane at lane
  have old : a.pivot ∈ y.all := inAll (b:=b) (by rw [lane];exact List.mem_of_getElem? loc)
  have new_ : a'.pivot ∈ y.all := inAll (b:=b) (e ▸ List.getElem_mem hi')
  have nd := (List.nodup_cons.mp graph.unique).2
  have first := (List.nodup_append.mp (List.nodup_append.mp nd).1).1
  have simple := (List.nodup_append.mp (List.nodup_append.mp first).1).1
  have pivot := List.inj_on_of_nodup_map simple old new_ (eq.trans addr.symm)
  rw [pivot] at loc left right
  have vis := public_mem_hull graph logic new_ edit.pivot.1 addr
  have clear := isolated graph logic (b:=b) (j:=j) (by rw [lane];exact loc) vis no
  let ext := s.extra (R:=35) (K:=spare)
  have run := unhook.bank_runs ext go
  rw [show (wide s).extend ext = s from Store.extend_base _] at run
  refine ⟨_,w,y,a',x,j,run,?_⟩
  rw [show wide (t.extend ext) = t from Store.base_extend ..]
  exact ⟨zero,one,nine,sp,keys,out,graph,logic,src,read,addr,point,bse,clear,g,l,same,loc,left,right⟩

end DCH.Unified.Merger.DisjointCoreFront

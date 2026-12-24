module

public import DCH.Unified.Merger.SmallSideMerger.Links
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


open ScanSafety

def tick (next prev : Fin 10) : Step 16 10 :=
  .seqList [.write 10 prev 11,.copy 10 11,.read 10 next 10]

def sweep (next prev : Fin 10) : CertRefine.Program :=
  repeatWhileNeq 10 8 8 ((tick next prev).toRoutine 8)

def finish (w : Word) : List Cell → Word
  | [] => w
  | c::cs => finish (.ptr c.addr) cs

theorem finish_eq (xs : List Cell) : finish .nil xs = lastPtr xs := by
  have aux (w : Word) (c : Cell) (cs : List Cell) :
      finish w (c::cs) = head (cs.reverse ++ [c]) := by
    induction cs generalizing c w with
    | nil => rfl
    | cons x xs ih =>
      rw [finish,ih,List.reverse_cons,List.append_assoc]
      cases xs.reverse <;> rfl
  cases xs with
  | nil => rfl
  | cons c cs => rw [aux,lastPtr,List.reverse_cons]

variable {s : Mem} {h frame : Rows 10} {xs : List Cell} {j f : Fin 10}

theorem sweep_runs (heap : s.heap = h ∪ frame) (dis : h.Disjoint frame)
    (src : Copy.Source h (.report j) xs) (nd : (xs.map Cell.addr).Nodup)
    (ne : j ≠ f) (cur : s.reg 10 = head xs) (nil : s.reg 8 = .nil)
    (bound : Ref h.keys (s.reg 11)) :
    ∃ t g, (sweep j f).Runs s t (7*xs.length+1) s.size ∧ t.heap = g ∪ frame ∧
      Edit f h g ∧ Back g f (s.reg 11) xs ∧ t.reg 11 = finish (s.reg 11) xs ∧
      (∀ i, i ∉ xs.map Cell.addr → g.lookup i = h.lookup i) ∧
      ∀ i : Fin 16, i ≠ 10 → i ≠ 11 → t.reg i = s.reg i := by
  induction xs generalizing s h with
  | nil =>
    exact ⟨s,h,whileNeq_done (cur.trans nil.symm),heap,
      ⟨rfl,fun _ r lk => ⟨r,lk,fun _ _ => rfl,.inl rfl⟩⟩,trivial,rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨⟨r,lk,_,z⟩,_,tail⟩ := src
    change r j = head cs at z
    rw [List.map_cons,List.nodup_cons] at nd
    let v := Function.update r f (s.reg 11)
    let a := h.insert c.addr v
    let u : Mem := ⟨((s.put 11 (.ptr c.addr)).put 10 (head cs)).reg,a ∪ frame⟩
    have rd : s.heap.lookup c.addr = some r := by
      rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
    change s.reg 10 = .ptr c.addr at cur
    have ev : (tick j f).exec s = some u := by
      simp +decide [tick,Step.seqList,Step.exec,cur,rd,u,Store.put,v,a,z,ne]
      rw [heap,Finmap.insert_union]
    have go : ((tick j f).toRoutine 8).Runs s u 5 s.size := (Step.sound _ _ ev).1
    have mod : Edit f h a := .set lk bound
    have still : Copy.Source a (.report j) cs :=
      reportSource_mono tail (fun _ m => Finmap.lookup_insert_of_ne _
        (fun e => nd.1 (e ▸ List.mem_map_of_mem m)))
    have prev : u.reg 11 = .ptr c.addr := by simp +decide [u,Store.put]
    have safe : Ref a.keys (u.reg 11) := by
      rw [prev,mod.keys]
      intro i e
      obtain rfl := Word.ptr.inj e
      exact Finmap.mem_of_lookup_eq_some lk
    obtain ⟨t,g,run,out,edit,path,last,pres,keep⟩ := ih (s:=u) rfl (mod.sep dis) still nd.2
      (by simp [u,Store.put]) (by simp +decide [u,Store.put,nil]) safe
    rw [prev] at path last
    have diff : s.reg 10 ≠ s.reg 8 := by simp [cur,nil]
    refine ⟨t,g,(whileNeq_step diff go run).mono (by rw [List.length_cons];omega)
      (by have := go.output_size; omega),out,mod.trans edit,
      ⟨⟨v,(pres _ nd.1).trans (Finmap.lookup_insert _),by simp [v]⟩,path⟩,last,?_,?_⟩
    · intro i m
      simp only [List.map_cons,List.mem_cons,not_or] at m
      exact (pres _ m.2).trans (Finmap.lookup_insert_of_ne _ m.1)
    intro i x y
    exact (keep i x y).trans (by simp [u,Store.put,x,y])

end DCH.Unified.Merger.SmallSideMerger

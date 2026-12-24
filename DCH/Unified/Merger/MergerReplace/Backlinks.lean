module

public import DCH.Unified.Merger.MergerReplace.Splice
public import DCH.Unified.Merger.MergerReplace.Pop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


namespace Wire
open CertRefine.Release (ids Thread)
open ScanSafety (Ref)

structure Edit (h g : Rows 10) : Prop where
  keys : g.keys = h.keys
  read : ∀ i v, h.lookup i = some v → ∃ r, g.lookup i = some r ∧
    (∀ j : Fin 10, j ≠ 6 → r j = v j) ∧ (r 6 = v 6 ∨ Ref h.keys (r 6))

def Prev (h : Rows 10) : Word → List Cell → Prop
  | _, [] => True
  | w, c::cs => (∃ r, h.lookup c.addr = some r ∧ r 6 = w) ∧ Prev h (.ptr c.addr) cs

variable {a h g b f : Rows 10} {xs : List Cell} {w : Word} {k : Cell → ℕ}

theorem Edit.refl (h : Rows 10) : Edit h h :=
  ⟨rfl,fun _ r lk => ⟨r,lk,fun _ _ => rfl,.inl rfl⟩⟩

theorem Edit.trans (u : Edit h g) (v : Edit g b) : Edit h b := by
  refine ⟨v.keys.trans u.keys,?_⟩
  intro i r lk
  obtain ⟨x,l,eq,z⟩ := u.read _ _ lk
  obtain ⟨y,m,same,p⟩ := v.read _ _ l
  refine ⟨y,m,fun _ ne => (same _ ne).trans (eq _ ne),?_⟩
  rcases p with p | p
  · rw [p];exact z
  exact .inr (u.keys ▸ p)

theorem Edit.changed (u : Edit h g) (old : Changed a h) : Changed a g := by
  refine ⟨u.keys.trans old.1,?_⟩
  intro i r lk
  obtain ⟨v,l,agree,x,y⟩ := old.2 _ _ lk
  obtain ⟨z,m,same,p⟩ := u.read _ _ l
  refine ⟨z,m,fun j n e => (same j e).trans (agree _ n e),?_,?_⟩
  · rw [same 5 (by decide)];exact x
  rcases p with e|p
  · rw [e];exact y
  exact old.1 ▸ p

theorem Edit.set {i : ℕ} {v : Row} (lk : h.lookup i = some v) (bound : Ref h.keys w) :
    Edit h (h.insert i (Function.update v 6 w)) := by
  refine ⟨by rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some lk)],?_⟩
  intro j r l
  by_cases e : j = i
  · subst j
    obtain rfl := Option.some.inj (l.symm.trans lk)
    exact ⟨_,Finmap.lookup_insert _,fun _ ne => Function.update_of_ne ne ..,
      .inr (by simpa using bound)⟩
  exact ⟨r,(Finmap.lookup_insert_of_ne _ e).trans l,fun _ _ => rfl,.inl rfl⟩

theorem Edit.sep (u : Edit h g) (dis : h.Disjoint f) : g.Disjoint f :=
  fun _ m => dis _ (Finmap.mem_keys.mp (u.keys ▸ Finmap.mem_keys.mpr m))

theorem Edit.source (u : Edit h g) (a : Copy.Source h (.report 5) xs) :
    Copy.Source g (.report 5) xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,l,x,y⟩,_,tail⟩ := a
    obtain ⟨v,m,e,_⟩ := u.read _ _ l
    exact ⟨⟨v,m,(e 0 (by decide)).trans x,(e 5 (by decide)).trans y⟩,trivial,ih tail⟩

theorem Prev.move (a : Prev h w xs) (same : ∀ i ∈ ids k xs, g.lookup i = h.lookup i) :
    Prev g w xs := by
  induction xs generalizing w with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,lk,eq⟩,tail⟩ := a
    exact ⟨⟨r,(same _ (.head _)).trans lk,eq⟩,ih tail (fun _ m => same _ (.tail _ (.tail _ m)))⟩

def step : Step regs 10 := .seqList [.write 10 6 11,.copy 10 11,.read 10 1 10]
def loop : Code := repeatWhileNeq 10 8 8 (step.toRoutine 8)

theorem loop_runs {s : State} (heap : s.heap = h ∪ f) (dis : h.Disjoint f)
    (thread : Thread h k xs) (nd : (ids k xs).Nodup)
    (cur : s.reg 10 = head xs) (nil : s.reg 8 = .nil) (bound : Ref h.keys (s.reg 11)) :
    ∃ t g, loop.Runs s t (7*xs.length+1) s.size ∧ t.heap = g ∪ f ∧ Edit h g ∧
      Prev g (s.reg 11) xs ∧ (∀ i, i ∉ ids k xs → g.lookup i = h.lookup i) ∧
      ∀ i : Fin regs, i ≠ 10 → i ≠ 11 → t.reg i = s.reg i := by
  induction xs generalizing s h with
  | nil =>
    exact ⟨s,h,whileNeq_done (cur.trans nil.symm),heap,.refl _,trivial,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨⟨r,lk,z,_⟩,_,tail⟩ := thread
    change (c.addr :: k c :: ids k cs).Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    let v := Function.update r 6 (s.reg 11)
    let a := h.insert c.addr v
    let u : State := ⟨((s.put 11 (.ptr c.addr)).put 10 (head cs)).reg,a ∪ f⟩
    have rd : s.heap.lookup c.addr = some r := by
      rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
    change s.reg 10 = .ptr c.addr at cur
    have ev : step.exec s = some u := by
      simp +decide [step,Step.seqList,Step.exec,cur,rd,u,Store.put,v,a,z]
      rw [heap,Finmap.insert_union]
    have go : (step.toRoutine 8).Runs s u 5 s.size := (Step.sound _ _ ev).1
    have mod : Edit h a := .set lk bound
    have same : ∀ i ∈ ids k cs, a.lookup i = h.lookup i := fun _ m =>
      Finmap.lookup_insert_of_ne _ (fun e => nd.1.2 (e ▸ m))
    have prev : u.reg 11 = .ptr c.addr := by simp +decide [u,Store.put]
    have safe : Ref a.keys (u.reg 11) := by
      rw [prev,mod.keys]
      intro i e
      obtain rfl := Word.ptr.inj e
      exact Finmap.mem_of_lookup_eq_some lk
    obtain ⟨t,g,run,out,edit,path,pres,keep⟩ := ih (s:=u) rfl (mod.sep dis) (tail.lift same)
      nd.2.2 (by simp [u,Store.put]) (by simp +decide [u,Store.put,nil]) safe
    rw [prev] at path
    have ne : s.reg 10 ≠ s.reg 8 := by simp [cur,nil]
    refine ⟨t,g,(whileNeq_step ne go run).mono (by rw [List.length_cons];omega)
      (by have sz := go.output_size; omega),out,mod.trans edit,
      ⟨⟨v,(pres _ nd.1.2).trans (Finmap.lookup_insert _),by simp [v]⟩,path⟩,?_,?_⟩
    · intro i m
      change i ∉ c.addr :: k c :: ids k cs at m
      simp only [List.mem_cons,not_or] at m
      exact (pres _ m.2.2).trans (Finmap.lookup_insert_of_ne _ m.1)
    intro i x y
    exact (keep i x y).trans (by simp [u,Store.put,x,y])

end Wire

end DCH.Unified.Merger.MergerReplace

module

public import DCH.Merger.Machine.ClippedWindowWalk
public import DCH.Merger.Machine.ClippedMarkEntry
import Mathlib.Tactic

/-! Open the changing clipped array from the source guards saved by
Replace. Empty source ends, an empty packet, and a one-point array use
the same program as an interior replacement. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay SpliceView ApplyShortcuts SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def windowCells (pre fresh suffix : List Cell) := pre.getLast?.toList++fresh++suffix.head?.toList

private theorem source_parts (pre fresh suffix : List Cell) :
    pre.dropLast++windowCells pre fresh suffix++suffix.tail=pre++fresh++suffix := by
  have l : pre.dropLast++pre.getLast?.toList=pre := by
    by_cases h : pre=[]
    · simp [h]
    · rw [List.getLast?_eq_some_getLast h]
      exact List.dropLast_concat_getLast h
  have r : suffix.head?.toList++suffix.tail=suffix := by cases suffix <;> rfl
  simpa only [windowCells,List.append_assoc] using congrArg₂ (fun x y => x++fresh++y) l r

def startWindow : Code :=
  .branch (.equal 7 5) (.branch (.equal 29 5) (assign (.copy 8 154)) (assign (.copy 29 154))) (assign (.copy 7 154))
def stopWindow : Code := .branch (.equal 8 5) (assign (.copy 5 158)) (load 8 1 158)
def bootWindow : Code := .seq startWindow <| .seq stopWindow <| .seq (assign (.clear 156)) windowTest
def collectWindow (side : Bool) := Routine.seq 5 (bootWindow.code 5) (windowLoop side)

private theorem word_head (qs : List Cell) : word qs.head?=head qs := by cases qs <;> rfl
private theorem head_word (qs : List Cell) : head qs=windowAt qs .nil := by cases qs <;> rfl

private theorem boot_window (s : Mem) (pre fresh suffix : List Cell)
    (l : s.reg 7=word pre.getLast?) (p : s.reg 29=head fresh) (r : s.reg 8=word suffix.head?) (nil_ : s.reg 5=.nil)
    (links : Links s.heap 1 (suffix.map Cell.addr) .nil) :
    let qs := windowCells pre fresh suffix
    let stop := windowAt suffix.tail .nil
    ∃t,bootWindow.exec s=some t ∧ t.heap=s.heap ∧ t.reg 154=windowAt qs stop ∧ t.reg 158=stop ∧
      t.reg 156=.nil ∧ t.reg 159=.scalar (if t.reg 154=t.reg 158 then 0 else 1) ∧ ∀j : Reg,j.val<150 → t.reg j=s.reg j := by
  let qs := windowCells pre fresh suffix
  let stop := windowAt suffix.tail .nil
  let a := s.put 154 (windowAt qs stop)
  let b := a.put 158 stop
  let c := b.put 156 .nil
  let t := c.put 159 (.scalar (if c.reg 154=c.reg 158 then 0 else 1))
  have begin_ : startWindow.exec s=some a := by
    cases left : pre.getLast? <;> cases fresh <;> cases suffix <;>
      simp [startWindow,Script.exec,Comparison.target,l,r,p,nil_,left,word,head,windowAt,nextAt,qs,stop,windowCells,
        a,assign,Atom.exec,Assignment.eval]
  have finish : stopWindow.exec a=some b := by
    have right : a.reg 8=word suffix.head? := r
    have nilA : a.reg 5=.nil := nil_
    cases suffix with
    | nil => simp [stopWindow,Script.exec,Comparison.target,right,word,nilA,b,stop,windowAt,nextAt,assign,Atom.exec,Assignment.eval]
    | cons q qs =>
      have rt : a.reg 8=.ptr q.addr := right
      have field : read a.heap q.addr 1=some stop := links.1
      have get : (load 8 1 158 : Code).exec a=some b := read_exec rt field
      simp only [stopWindow,Script.exec,Comparison.target,rt,nilA,reduceCtorEq,decide_false,Bool.false_eq_true,↓reduceIte,Option.bind_some,get]
  have clear : (assign (.clear 156) : Code).exec b=some c := rfl
  refine ⟨t,by simp only [bootWindow,Script.exec,begin_,Option.bind_some,finish,clear,test_window,t],
    rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j low
  have off (i : Fin 192) (high : 150 ≤ i.val) : j≠i := fun h => (low.trans_le high).ne (congrArg Fin.val h)
  simp only [t,c,b,a,Store.put,Function.update_of_ne (off 154 (by decide)),Function.update_of_ne (off 158 (by decide)),
    Function.update_of_ne (off 156 (by decide)),Function.update_of_ne (off 159 (by decide))]

variable {was : Storage} {t s : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
local notation "V" => List.toFinset (Inputs.side I d)
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "U" => List.toFinset (Inputs.side (Inputs.replace I d p L) d)

theorem collect_window (post : SplicePost was t I d p L dir l r A B es xs slots)
    (c : ApplyShortcuts.Cursor) (view : c.view L=post.view) (addr : Shortcut→ℕ)
    (input : WindowInput s d (post.chain d) (apply c L).chain (c.owners L).candidates addr
      (word post.guards.before.getLast?) (head xs) (word post.guards.after_.head?)) :
    let out := allCutSamples (apply c L).window
    ∃u,(collectWindow d).Runs s u (bootWindow.cost+1+perEdge d*(L.length+2)+1) (s.size+out.length) ∧
      u.size=s.size+out.length ∧ Nonempty (SampleStack u out.reverse s.heap.keys) ∧ Grows s.heap u.heap ∧
      ∀j : Reg,j.val<150 → u.reg j=s.reg j := by
  let pre := post.guards.before
  let tail_ := post.guards.after_
  let qs := windowCells pre xs tail_
  let stop := windowAt tail_.tail .nil
  let mark := fun z : Cell => (c.owners L).mark z.point
  have split : post.chain d=pre.dropLast++qs++tail_.tail := by rw [source_parts];simp [pre,tail_,SplicePost.chain,Capture.patched]
  have path : Links s.heap 1 (qs.map Cell.addr) stop := by
    have path := input.forward
    rw [split,List.map_append,List.map_append,links_append,links_append] at path
    exact path.1.2
  have suffix : Links s.heap 1 (tail_.map Cell.addr) .nil := by
    have path := input.forward
    have eq : post.chain d=(pre++xs)++tail_ := by simp [pre,tail_,SplicePost.chain,Capture.patched]
    rw [eq,List.map_append,links_append] at path
    exact path.2
  have apart (a : Cell) (inside : a∈qs) : Word.ptr a.addr≠stop := by
    have nd := input.unique
    rw [split,List.map_append,List.map_append,List.nodup_append] at nd
    cases h : tail_.tail with
    | nil => simp [stop,windowAt,h,nextAt]
    | cons b bs =>
      intro eq
      have id : a.addr=b.addr := Word.ptr.inj (by simpa [stop,windowAt,h,nextAt] using eq)
      exact nd.2.2 _ (List.mem_append_right _ (List.mem_map_of_mem inside)) _ (List.mem_map_of_mem
        (List.mem_of_mem_head? (by rw [h];rfl : tail_.tail.head?=some b))) id
  have qsPts : qs.map Cell.point=(c.view L).patch := by
    have left : pre.getLast?.map Cell.point=(c.view L).leftEnd := view ▸ post.neighbors false
    have right : tail_.head?.map Cell.point=(c.view L).rightEnd := view ▸ post.neighbors true
    simp only [qs,windowCells,List.map_append,←Option.toList_map,left,right,post.packetPoints,SpliceView.patch,Cursor.view]
  have mapped : qs.map mark=(apply c L).window := by
    change qs.map ((c.owners L).mark ∘ Cell.point)=(c.view L).patch.map (c.owners L).mark
    rw [←List.map_map,qsPts]
  have ends (q : Cell) (m : q∈qs) : Nonempty (EdgeEnd s.heap d q (mark q) addr) := by
    have full : q∈post.chain d := split ▸ List.mem_append_left _ (List.mem_append_right _ m)
    have live : mark q∈(apply c L).window := mapped ▸ List.mem_map_of_mem m
    exact input.endpoints q full (mark q) (List.mem_append_left _ (List.mem_append_right _ live)) rfl
  obtain ⟨v,boot,heap,ptr,end_,empty,flag,held⟩ := boot_window s pre xs tail_ input.guardLeft input.freshHead input.guardRight input.null suffix
  have blank : SampleStack v [] s.heap.keys := ⟨[],rfl,empty,trivial,by simp,heap ▸ Finset.Subset.refl _,by simp⟩
  obtain ⟨u,walk,size,stack,grows,keep⟩ := window_loop v blank d addr mark qs stop (heap ▸ path) (fun q m => heap ▸ ends q m)
    (fun _ _ k mem => heap ▸ input.equations k (List.mem_of_find?_eq_some mem)) apart ptr end_
    ((held _ (by decide)).trans input.null) ((held _ (by decide)).trans input.zero) flag
  have content : windowSamples mark qs=allCutSamples (apply c L).window := congrArg allCutSamples mapped
  have sz : v.size=s.size := congrArg (fun h => h.keys.card) heap
  have len : qs.length≤L.length+2 := by simpa only [←qsPts,List.length_map] using (show (c.view L).patch.length≤L.length+2 from (c.view L).patch_length)
  have bound := Nat.mul_le_mul_left (perEdge d) len
  exact ⟨u,(Routine.seq_runs 5 (bootWindow.sound 5 boot).1 walk).mono (by omega) (by rw [content,sz];omega),
    by simpa only [sz,content] using size,by simpa only [content,List.append_nil] using stack,heap ▸ grows,
    fun i low => (keep i low).trans (held i low)⟩

def stageBuffer (d : Bool) := Routine.seq 5 (startMarks d) (collectWindow d)

/-- From the actual public splice, opening and marking the packet and
collecting the entire changing array form a single execution on either
input side. Both guards and all clipped samples are located by the program. -/
theorem stage_buffer (post : SplicePost was t I d p L dir l r A B es xs slots) {registers : Fin 10→Word}
    (old : Ready ⟨registers,was⟩ I dir l r A B es) (legal : LegalReplace I d p L)
    (atlas : Capture.Atlas I (fun g => cells g A B)) {room : Point→Bool→ℕ} (arcs : atlas.Stored was (locate es) room)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,room q g∉footprint dir l r A B es)
    (uniq : ∀q∈(A++B).map Cell.point,∀z∈(A++B).map Cell.point,∀f g,room q f=room z g → q=z ∧ f=g)
    {H : Finset Shortcut} (marks : List MarkedVertex) (rep : ApplyShortcuts.Rep S V H marks)
    (idx : Resident was d V H marks (locate es) (footprint dir l r A B es)) (equations : ∀k∈H,Equation was idx.address k) :
    ∃c : ApplyShortcuts.Cursor,c.chain=marks ∧ c.view L=post.view ∧
      let changed := apply c L
      let live := retain H changed.discard
      let out := allCutSamples changed.window
      ∃u,(stageBuffer d).Runs t u
        ((49+perMark d+perProjection d)*L.length+(readAnchors d).cost+Capture.purge.cost+41+1+
          (bootWindow.cost+1+perEdge d*(L.length+2)+1)) (t.size+5*L.length+out.length) ∧
        u.size=t.size+5*L.length+out.length ∧ out.length≤3*(L.length+2) ∧
        (∃v : Mem,WindowInput v d (post.chain d) changed.chain (c.owners L).candidates idx.address
          (word post.guards.before.getLast?) (head xs) (word post.guards.after_.head?) ∧ MarkFrame t v ∧ Nonempty (Prepared post room atlas v) ∧ Grows v.heap u.heap ∧ (∀j : Reg,j.val<150 → u.reg j=v.reg j) ∧ Nonempty (SampleStack u out.reverse v.heap.keys)) ∧
        ApplyShortcuts.Rep S U live changed.chain ∧
        ∀m∈changed.chain,Nonempty (AttachedMark u.heap d (post.loc m.p) m idx.address) := by
  obtain ⟨c,chain,view,s,ks,first,sz,_,updated,window,frame,prepared,bindings,_⟩ := stage_marks post old legal atlas arcs private_ uniq marks rep idx equations
  obtain ⟨u,second,size,stack,grow,regs⟩ := collect_window post c view idx.address window
  have count := samples_length (apply c L).window
  have width : (apply c L).window.length≤L.length+2 := by simpa only [apply,List.length_map] using (show (c.view L).patch.length≤L.length+2 from (c.view L).patch_length)
  refine ⟨c,chain,view,u,(Routine.seq_runs 5 first second).mono le_rfl (by omega),by omega,by omega,⟨s,window,frame,prepared,grow,regs,stack⟩,updated,?_⟩
  intro m mem
  obtain ⟨r⟩ := bindings m mem
  exact ⟨⟨r.room,r.book,r.record,grow.read r.root,grow.read r.ptr,grow.read r.mark,grow.read r.column,grow.read r.owner,
    fun h => by obtain ⟨i,read_⟩ := r.direct h;exact ⟨i,grow.read read_⟩⟩⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
